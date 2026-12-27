/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Run

import all Lean.Compiler.LCNF.Basic

/-!
# The bodies of the contract route with count steps

The bodies that `ContractLine.checkCountedWith` accepts run with the counts (`CountsReady 0`) next
to the memory-reading invariant `good` of the route. Their nodes and steps are in
`Contract/Counted/Run.lean`.

* `CalleeBodyReadyWith.countedFramedLocatedRecursiveOnSites`: the body simulation on the facts of
  its nodes (`CountedDropSites`);
* `CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops`: the next result, with the calls of
  the table of the exported `Nat` runtime functions (`NatCallsRefineAt`), of the exact quotients
  (`TableCallsRefineAt Source.Model.ExactOp.table`) and of the reads of a byte array
  (`TableCallsRefineAt Source.Model.ByteArrayOp.table`), on the states of an invariant
  `invariant` of the source states that every `let` of the body keeps (`LetPreservesWith`) and every
  nonpersistent increment and scalar store keeps, for the bodies
  certified at every `drops`; at `drops = true` every decrement of the body (`countedDecIds`) is
  `CountedDropFrees` (`decs`), a checked one is
  `LocatedEntryRelation.countedCheckedDecFreeingRecursiveWith` and a call of the header's
  decrement `LocatedEntryRelation.countedDecCallAtRecursiveWith`;
  `CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` is its instance at the closed calls with
  the `Array` calls alone and locals of big numbers (`CountedDropFrees.of_mpz`);
* `CalleeBodyReadyWith.countedFramedLocatedRecursive_at`: every body certified at
  `counted = true` (`CalleeBodyReadyWith … true … false`) that passes `ContractLine.checkCounted`
  has a framed simulation at the entry premise `WithCounts 0 good` and the result relation
  `ResultRelationAt (WithCounts 0 good)`, for every `good` with the laws of `TieKeeps` that
  every nonpersistent increment keeps (`KeepsIncrementZero`), and a scalar store into an object
  (`KeepsReplaceStore`) and target activity that keeps every block (`KeepsPreserveTarget`) keep,
  whose typed calls refine under `WithCounts 0 good`. The increments are
  `countedIncRecursiveWith_zero`, the constructors of a heap object
  `countedReferenceConstructorLetRecursiveWith`, followed by their front chain of scalar setters
  (`ScalarSetChain.countedRecursiveWith`), the erased values and the constructors without fields
  `countedBoxedScalarLetRecursiveWith`; every other step is the step of
  `framedLocatedRecursive_at` at `WithCounts 0 good`.

All results are operational refinement statements (compiler IR → C refinement) for every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC.SemanticBridge

section CountedRoute

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

namespace CalleeBodyReadyWith

/--
**The body simulation of the contract route with count steps, on the facts of its nodes, with
the `Nat` calls, the reads of a byte array and final drops.**

`CalleeBodyReadyWith.framedLocatedRecursive_at` at the bodies certified at `counted = true` and
any `drops` that pass `ContractLine.checkCountedWith drops`: their count steps are nonpersistent
increments and, at `drops = true`, decrements of one reference that may be the last one: at every
dropped local, `CountedDropFrees` (`sites.decs`): a checked decrement `lean_dec(x)` is
`LocatedEntryRelation.countedCheckedDecFreeingRecursiveWith` (a final count frees a constructor
whose fields stay alive or a big number with its header, or any object of the kinds of the loop
together with its release cascade of `ReleaseKinds`) and a call `lean_dec_ref(x)` or
`lean_dec(x)` of the runtime header is `LocatedEntryRelation.countedDecCallAtRecursiveWith` (a
final count runs the release cascade of `ReleaseKinds`, `DecrementFreesAt`),
and every call refines under `WithCounts 0 good`, also, at a name that no declaration of `checked`
has, from the arguments that the C functions take (`entries`). For an invariant `good` with the
laws of the tie (`TieKeeps`), of an increment (`KeepsIncrementZero`), of a scalar store
(`KeepsReplaceStore`) and of target activity that keeps every block (`KeepsPreserveTarget`), the
body simulates under the one entry premise `WithCounts 0 good`: the counts of every heap object and
`good`. It does so at a fact `facts node` of the source states at each node of the body
(`CountedDropSites`, `sites`, at every `CountedSuffix` of the body), from the fact `facts code` of
the body: every `let` steps from its fact to the fact of its continuation, a call with its
precondition `pre` at its fact (`CountedLetSite`); a
nonpersistent increment steps from its fact to the fact of its continuation, a persistent
increment and a `cases` block carry their fact to their continuation and to their arms, the
scalar and `size_t` stores after a constructor keep the fact of the code after them, and at
`drops = true` a dropped local is `CountedDropFrees` from the fact of its decrement to the fact
of its continuation. The increment is
`LocatedEntryRelation.countedIncRecursiveWith_zero`; a constructor of a
heap object is `LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith` followed by the
scalar setters on it (`ScalarSetChain.countedRecursiveWith`), an erased value or a constructor
without fields `LocatedEntryRelation.countedBoxedScalarLetRecursiveWith`; the other steps keep the
counts (`TieSteps.preserveCounts`, `TieSteps.writeCounts`, `TieSteps.freeListCounts`). A call
also carries a frame condition `within` of the caller's frame that the calls refine under, beside
`WithCounts 0 good`: it holds at the entry of every callee (`withinEntry`), outlives an extension of
the memory that keeps the caller's blocks (`withinExisting`) and the assignment of the call's result
(`withinAssign`); at `within = fun _ _ _ => True` these premises hold. The calls run in the closed
calls over `primitives` with the `Array` calls, the `Nat` calls, the exact quotients and the reads
of a byte array, as in `CalleeBodyReadyWith.framedLocatedRecursive_withinTable`: a call of an
operation of the table of the exported `Nat` runtime functions refines under `WithCounts 0 good`
(`NatCallsRefineAt`), a call of an exact quotient or of a read of a byte array refines under it at
the present parameters (`TableCallsRefineAt Source.Model.ExactOp.table`, `bytes`), and a call of
a name of `functions` outside `P` is a call of `primitives` with the `Array` calls (`rows`).
When `tails = true`, a self tail call (direct or buffered) is `JoinedCallee.selfTailLetWith`
(`selfTailBufferedLetWith`) from the restarts of the self tail calls at `_start` at every
continuation under the entry premise `WithCounts 0 good` and the fact of the self tail `let`
(`invariantPremises`, dropped again by `LocatedRecursiveWith.of_invariantPremises`), to the result
relation of the conclusion (`restarts`, `SelfTailRestartWith`), at the arguments of a call whose
values meet `pre` on every state of that fact (`sites.steps.lets` at the self tail `let`,
`SelfTailSite.value_eq`); at `tails = false`
there is no self tail call and `restarts` holds by default; a restart under `WithCounts 0 good`
alone is one under both (`SelfTailRestartWith.append_entryPremises`).
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops` is the instance at one invariant for
every node (`CountedSites.of_invariant`). It holds for every program.
-/
theorem countedFramedLocatedRecursiveOnSites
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
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          ((primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table).withTable
            Source.Model.ByteArrayOp.table).call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    {facts : Code .impure → Option (CertiLean.Runtime.State → Prop)}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refined :
      CallsRefineOn pre (fun allocation state memory =>
          WithCounts 0 good allocation state memory ∧ within allocation state memory)
        program runtime projectionIds P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext
        callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (exacts :
      TableCallsRefineAt Source.Model.ExactOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (bytes :
      TableCallsRefineAt Source.Model.ByteArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {drops tails : Bool}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails drops code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked code = true)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state ∧ (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun
              (ClightCallRunAt
                (fun allocation state memory =>
                  WithCounts 0 good allocation state memory ∧ within allocation state memory)
                program runtime projectionIds) P name
              function resultTyped arguments state finalState result) P functions R)
    {bigs closures scalars containers : Bool}
    (sites :
      CountedDropSites projectionIds good { primitives with call := R } pre drops bigs facts code
        closures scalars containers)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (withinExisting :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state laterState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          within allocation state memory → within laterAllocation laterState laterMemory)
    (withinAssign :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state laterState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃composites : CompositeEnvironment⦄
        ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄ ⦃localType type : Clight.CType⦄
        ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄ ⦃value : Value⦄,
        targetLocals identifier = some (block, localType) →
          Memory.assignLocation composites type memory block offset bitfield value =
            some laterMemory →
          within allocation state memory → within allocation laterState laterMemory)
    (withinEntry :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          within allocation state memory)
    (restarts :
      tails = true →
        ∀ (declaration : LetDecl .impure) (next : Code .impure)
          (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          (∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            InvariantHolds (facts (.let declaration next)) source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                argumentArray.toList values →
                pre callee.directContext.currentFunction values source) →
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            ([WithCounts 0 good] ++ invariantPremises (facts (.let declaration next)))
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation)) :=
      by exact fun allowed => absurd allowed Bool.false_ne_true)
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
      nofun) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (facts code) program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] := by
  have run : CountedRun .none certified program runtime projectionIds P primitives
      functions callee R good pre within pointers cells checked reserved rootMemory returnType
      targetLocals rootAllocation staticValue value excluded :=
    { programInput := checkedProgramInput, baseContext_eq
      closed := fun _ _ _ _ _ called =>
        Source.closedCall_of_le (fun _ _ _ _ _ =>
            CertiLean.Runtime.Primitives.withTables_of_withTable (kind := .bytes) fun _ _ => id)
          (closed _ _ _ _ _ called)
      keeps := keeps.toTieSteps, keepsIncrement, keepsPreserve, refined, arrays, nats, exacts
      runtimeCalls := fun kind _ call op named symbol outside stuck dropped _ =>
        (TableCallsRefineAt.familyOp .bytes .none (fun _ _ => id) bytes closed ⟨kind, op⟩ call named
          symbol outside stuck dropped.1).1
      rows, entries, placed, reads, valueTyped, filled, onceReads, withinExisting, withinAssign,
      withinEntry }
  induction ready generalizing executionContinuation with
  | «return» fvarId =>
      exact LocatedRecursiveWith.returnLocal_at (fvarId := fvarId)
        (fun _ _ _ _ relation freedEquation tied =>
          keeps.freeListCounts tied relation
            (fun _ member => localBlock_of_mem_blocksOfLocals member)
            freedEquation)
        returnsReady.returned
  | unreachable type header =>
      exact LocatedRecursiveWith.unreachable_at (certified := certified)
        (primitives := { primitives with call := R })
        (functionDeclaration := callee.declaration)
        ⟨checkedProgramInput, run.directContext_eq, callee.functionNames⟩ header type
  | erased boxHeader literalRefinement valueShape objectType nextReady nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.erased boxHeader literalRefinement valueShape objectType nextReady)
        (isTailCall_let_eq_false (by simp [valueShape])) (isTailCall_let_eq_false (by simp
        [valueShape])) line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | scalarConstructor boxHeader literalRefinement valueShape scalar fit objectType nextReady
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.scalarConstructor boxHeader literalRefinement valueShape scalar fit objectType nextReady)
        (isTailCall_let_eq_false (by simp [valueShape])) (isTailCall_let_eq_false (by simp
        [valueShape])) line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | natural literalHeader literalRefinement valueShape range objectType nextReady nextRecursive
      =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.natural literalHeader literalRefinement valueShape range objectType nextReady)
        (isTailCall_let_eq_false (by simp [valueShape])) (isTailCall_let_eq_false (by simp
        [valueShape])) line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | scalarLiteral literalRefinement valueShape scalarLiteral nextReady nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.scalarLiteral literalRefinement valueShape scalarLiteral nextReady)
        (isTailCall_let_eq_false (by simp [valueShape])) (isTailCall_let_eq_false (by simp
        [valueShape])) line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | box includes scalarBoxHeader boxingRefinement littleEndian valueShape nextReady nextRecursive
      =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.box includes scalarBoxHeader boxingRefinement littleEndian valueShape nextReady)
        (isTailCall_let_eq_false (by simp [valueShape])) (isTailCall_let_eq_false (by simp
        [valueShape])) line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | constructor includes setterHeader valueShape reference nextReady nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.constructor includes setterHeader valueShape reference nextReady)
        (isTailCall_let_eq_false (by simp [valueShape])) (isTailCall_let_eq_false (by simp
        [valueShape])) line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | @constructorSetters declaration code info _ includes setterIncludes setterHeader setters
      littleEndian valueShape reference _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have next := nextRecursive (ContractLine.checkCountedWith_strip declaration.fvarId line.2)
        (sites.sub (.letNext (CountedSuffix.strip declaration.fvarId code)))
        ((ScalarSetChain.strip_chain declaration.fvarId code).codeReady_tail
          returnsReady.letDecl_next)
        (executionContinuation := executionContinuation)
      have site := (sites.steps.lets .refl).of_ctor valueShape
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith
          (certified := certified) (functionDeclaration := callee.declaration) includes
          checkedProgramInput run.directContext_eq callee.functionNames setterHeader valueShape
          reference (by decide) (fact := InvariantHolds (facts _))
          (nextFact := fun state =>
            InvariantHolds (facts (ScalarSetChain.strip declaration.fvarId code)) state ∧
              LocalCount declaration.fvarId 1 state)
          (fun holds _ evaluation =>
            ⟨site.2.1 holds evaluation,
              LocalCount.constructorLet valueShape reference evaluation⟩)
          (extra := good)
          (fun allocated extension frames ⟨_, relation⟩ holds => by
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp allocated
            exact keeps.allocateConstructor holds relation extension
              fun address object found => (frames address object found).2)
          (ScalarSetChain.countedRecursiveWith (primitives := { primitives with call := R })
            setterIncludes ⟨checkedProgramInput, run.directContext_eq, callee.functionNames⟩ setters
            littleEndian keepsStore keepsPreserve
            (fun holds set => ⟨site.2.2.1 holds.1 set, holds.2.scalarSet set⟩)
            (fun holds set => ⟨site.2.2.2 holds.1 set, holds.2.usizeSet set⟩)
            (fun holds => holds.2.countedAt) (ScalarSetChain.strip_chain declaration.fvarId code)
            (fun valid avoids below unreserved _ _ _ _ _ located counts holds =>
              LocatedRecursiveWith.counted_of_withCounts next valid avoids below unreserved
                located counts holds.1)))
  | projection projectionIds_eq certificate composites_eq valueShape objectType nextReady
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.projection projectionIds_eq certificate composites_eq valueShape objectType nextReady)
        (isTailCall_let_eq_false (by simp [valueShape])) (isTailCall_let_eq_false (by simp
        [valueShape])) line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | unboxUInt32 _ _ _ valueShape | unboxNarrow _ _ _ valueShape =>
      simp [ContractLine.checkCountedWith, ContractLine.checkValue,
        valueShape] at line
  | call call notTail parameterTypes variables resultType nextReady nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.call call notTail parameterTypes variables resultType nextReady)
        notTail notTail line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | rowCall call notTail outside variables resultTyped nextReady nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.rowCall call notTail outside variables resultTyped nextReady)
        notTail notTail line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | externCall call notTail parameterTypes variables externCalls resultType nextReady
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.externCall call notTail parameterTypes variables externCalls resultType nextReady)
        notTail notTail line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | persistentInc _ nextRecursive =>
      simp only [ContractLine.checkCountedWith] at line
      exact LocatedRecursiveWith.persistentInc_entryPremise
        ((nextRecursive line (sites.sub (.incNext .refl)) returnsReady.increment_next).mono_holds
          (sites.steps.persistentIncs .refl))
  | persistentDec => simp [ContractLine.checkCountedWith] at line
  | scalarIf discriminantType route armsReady armsRecursive =>
      simp only [ContractLine.checkCountedWith] at line
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed holds rootExtension preserved execution => by
          obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
          exact LocatedEntryRelation.scalarIfSimulation shape run.compatibility discriminantType
            (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
            located typed execution fun alternative member _ armLocated armExecution =>
              (armsRecursive alternative member
                  (ContractLine.checkCountedWith_of_alternativeList line alternative
                    member)
                  (sites.sub (.arm member .refl))
                  (returnsReady.alternative member)).elim_entryPremise premises armLocated tied
                typed (sites.steps.arms .refl alternative member holds) rootExtension preserved
                armExecution
  | scalarSwitch route lookup byte armsReady armsRecursive =>
      simp only [ContractLine.checkCountedWith] at line
      apply LocatedRecursiveWith.scalarSwitch_entryPremise route lookup byte
        (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
      intro alternative member armContinuation same
      have arm := armsRecursive alternative member (executionContinuation := armContinuation)
        (ContractLine.checkCountedWith_of_alternativeList line alternative member)
        (sites.sub (.arm member .refl)) (returnsReady.alternative member)
      rw [same] at arm
      exact arm.mono_holds (sites.steps.arms .refl alternative member)
  | inc counted_eq includes header small nextReady nextRecursive =>
      simp only [ContractLine.checkCountedWith] at line
      exact run.incStep (.inc counted_eq includes header small nextReady)
        (sites.steps.incs .refl)
        (nextRecursive line (sites.sub (.incNext .refl)) returnsReady.increment_next)
  | pap _ _ _ _ _ _ _ valueShape =>
      simp [ContractLine.checkCountedWith, ContractLine.checkValue,
        valueShape] at line
  | groundRead member valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution notLocal nextReady nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.groundRead member valueShape objectType notCurrent infoRequired callMode referenceMode
          parameters signatureObject identifierResolution notLocal nextReady)
        (notTail_of_read valueShape notCurrent) (notTail_of_read valueShape notCurrent) line.1
        (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
      callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
      cellResolution initResolution notLocal onceMember separated stateOffset initDefined
      nextReady nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
          callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
          cellResolution initResolution notLocal onceMember separated stateOffset initDefined
          nextReady)
        (notTail_of_read valueShape notCurrent) (notTail_of_read valueShape notCurrent) line.1
        (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | arrayCall op call named symbol notTail outside stuck dropped variables resultTyped nextReady
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.arrayCall op call named symbol notTail outside stuck dropped variables resultTyped
          nextReady)
        notTail notTail line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | selfTail allowed site header =>
      exact LocatedRecursiveWith.of_invariantPremises
        (callee.selfTailLetWith checkedProgramInput baseContext_eq site header
          (restarts allowed _ _ _ _ _
            (((sites.steps.lets .refl).call (.inl ⟨_, _, site.value_eq⟩)).2 _ _ site.value_eq)))
  | scalarGroundRead member valueShape surfaceEmission slotLowering notCurrent infoRequired
      callMode referenceMode parameters signature identifierResolution notLocal nextReady
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.scalarGroundRead member valueShape surfaceEmission slotLowering notCurrent infoRequired
          callMode referenceMode parameters signature identifierResolution notLocal nextReady)
        (notTail_of_read valueShape notCurrent) (notTail_of_read valueShape notCurrent) line.1
        (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | selfTailBuffered allowed site =>
      exact LocatedRecursiveWith.of_invariantPremises
        (callee.selfTailBufferedLetWith site
          (restarts allowed _ _ _ _ _
            (((sites.steps.lets .refl).call (.inl ⟨_, _, site.value_eq⟩)).2 _ _ site.value_eq)))
  | isShared _ _ _ _ _ _ valueShape =>
      simp [ContractLine.checkCountedWith, ContractLine.checkValue,
        valueShape] at line
  | setTag | objectSet => simp [ContractLine.checkCountedWith] at line
  | checkedDec allowed counted_eq runtime_eq includes release projectionIds_eq objectLayout
      decrementRefinement nextReady nextRecursive =>
      exact run.decStep
        (.checkedDec allowed counted_eq runtime_eq includes release projectionIds_eq objectLayout
          decrementRefinement nextReady)
        (sites.decs allowed .refl) scalarHeaders
        (nextRecursive (Bool.and_eq_true_iff.mp line).2 (sites.sub (.decNext .refl))
          returnsReady.decrement_next)
  | mixedDec allowed counted_eq runtime_eq includes site helper decrementRefinement nextReady
      nextRecursive =>
      exact run.decStep
        (.mixedDec allowed counted_eq runtime_eq includes site helper decrementRefinement nextReady)
        (sites.decs allowed .refl) scalarHeaders
        (nextRecursive (Bool.and_eq_true_iff.mp line).2 (sites.sub (.decNext .refl))
          returnsReady.decrement_next)
  | externalDec allowed counted_eq includes header decrementRefinement nextReady
      nextRecursive =>
      exact run.decStep
        (.externalDec allowed counted_eq includes header decrementRefinement nextReady)
        (sites.decs allowed .refl) scalarHeaders
        (nextRecursive (Bool.and_eq_true_iff.mp line).2 (sites.sub (.decNext .refl))
          returnsReady.decrement_next)
  | ordinaryMemberCall call found internal notTail parameterTypes variables declared mask
      resultType caller other nextReady nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.ordinaryMemberCall call found internal notTail parameterTypes variables declared mask
          resultType caller other nextReady)
        notTail notTail line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | natCall op call named symbol notTail outside stuck present variables resultTyped nextReady
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.natCall op call named symbol notTail outside stuck present variables resultTyped
          nextReady)
        notTail notTail line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | presentedPrimitiveCall allowed counted_eq call notTail outside variables semantic nextReady
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.presentedPrimitiveCall allowed counted_eq call notTail outside variables semantic
          nextReady)
        notTail notTail line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | apply allowed => exact absurd allowed Bool.false_ne_true
  | exactCall op call named symbol notTail outside stuck dropped variables resultTyped nextReady
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.exactCall op call named symbol notTail outside stuck dropped variables resultTyped
          nextReady)
        notTail notTail line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)
  | runtimeCall row call named symbol notTail outside stuck dropped variables resultTyped
      nextReady nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      exact run.letStep
        (.runtimeCall row call named symbol notTail outside stuck dropped variables resultTyped
          nextReady)
        notTail notTail line.1 (sites.steps.lets .refl).letCall
        (fun _ _ _ => keeps.keepsConstructor _)
        (nextRecursive line.2 (sites.sub (.letNext .refl)) returnsReady.letDecl_next)

/--
**`countedFramedLocatedRecursiveOnSites` at one invariant for every node.** The body simulation of
the contract route with count steps on the states of every invariant `invariant` of the source
states that every `let` declaration of the body keeps (`LetPreservesWith`, `lets`) and every
nonpersistent increment (`incKeeps`), scalar store (`scalarKeeps`) and `size_t` store
(`usizeKeeps`) of a source state keeps, with `pre` at the calls on its states (`callsPre`) and,
at `drops = true`, every dropped local `CountedDropFrees` at it (`decs`): the constant facts of
`invariant` (`CountedSites.of_invariant`). At `invariant = none` the first four premises hold
(`CalleeBodyReadyWith.countedFramedLocatedRecursive_at`).
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` is the instance at the closed calls with the
`Array` calls alone and locals of big numbers (`CountedDropFrees.of_mpz`). It holds for every
program.
-/
theorem countedFramedLocatedRecursiveOnDrops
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
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          ((primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table).withTable
            Source.Model.ByteArrayOp.table).call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    (incKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool},
        InvariantHolds invariant source →
          CertiLean.Runtime.Increment value count check false source later →
            InvariantHolds invariant later)
    (scalarKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr},
        InvariantHolds invariant source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            InvariantHolds invariant later)
    (usizeKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat},
        InvariantHolds invariant source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            InvariantHolds invariant later)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refined :
      CallsRefineOn pre (fun allocation state memory =>
          WithCounts 0 good allocation state memory ∧ within allocation state memory)
        program runtime projectionIds P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext
        callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (exacts :
      TableCallsRefineAt Source.Model.ExactOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (bytes :
      TableCallsRefineAt Source.Model.ByteArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {drops tails : Bool}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails drops code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked code = true)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state ∧ (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun
              (ClightCallRunAt
                (fun allocation state memory =>
                  WithCounts 0 good allocation state memory ∧ within allocation state memory)
                program runtime projectionIds) P name
              function resultTyped arguments state finalState result) P functions R)
    (lets :
      ∀ declaration ∈ ContractLine.countedLets code,
        LetPreservesWith invariant { primitives with call := R } declaration)
    (callsPre :
      ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            InvariantHolds invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                arguments.toList values →
                pre name values source)
    {bigs closures scalars containers : Bool}
    (decs :
      drops = true → ∀ objectId ∈ countedDecIds code,
        CountedDropFrees projectionIds good invariant objectId bigs
          (closures := closures) (scalars := scalars) (containers := containers))
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (withinExisting :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state laterState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          within allocation state memory → within laterAllocation laterState laterMemory)
    (withinAssign :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state laterState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃composites : CompositeEnvironment⦄
        ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄ ⦃localType type : Clight.CType⦄
        ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄ ⦃value : Value⦄,
        targetLocals identifier = some (block, localType) →
          Memory.assignLocation composites type memory block offset bitfield value =
            some laterMemory →
          within allocation state memory → within allocation laterState laterMemory)
    (withinEntry :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          within allocation state memory)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          (∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            InvariantHolds invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                argumentArray.toList values →
                pre callee.directContext.currentFunction values source) →
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            ([WithCounts 0 good] ++ invariantPremises invariant)
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation)) :=
      by exact fun allowed => absurd allowed Bool.false_ne_true)
    (scalarHeaders :
      scalars = true → ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State}, good allocation source memory →
          PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory := by
      nofun) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] :=
  countedFramedLocatedRecursiveOnSites (facts := fun _ => invariant) checkedProgramInput
    baseContext_eq closed keeps keepsIncrement keepsStore keepsPreserve refined arrays nats exacts
    bytes rows ready line entries
    ⟨CountedSites.of_invariant (drops := false) incKeeps scalarKeeps usizeKeeps lets callsPre nofun,
      fun dropping => fun found =>
        decs dropping _ (found.countedDecIds_subset (by simp [countedDecIds]))⟩ returnsReady
    placed reads valueTyped filled onceReads withinExisting withinAssign withinEntry
    (fun allowed _ _ => restarts allowed) scalarHeaders

/--
**The body simulation of the contract route with count steps, on the states of an invariant.**
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops` at a call relation `R` contained in the
closed calls of `P` over `primitives` with the `Array` calls (`Primitives.withArrayCalls`) and at
drops of big numbers. Each call of `R` is a closed call with the `Nat` calls, the exact quotients
and the reads of a byte array as well (`Source.closedCall_of_le`); no operation of the table of the
exported `Nat` runtime functions, no exact quotient and no read of a byte array has a call there
(`TableCallsRefineAt.of_closedCall` at `Source.Model.NatCallOp.call_of_withArrayCalls`,
`Source.Model.ExactOp.call_of_withNatCalls` and `Source.Model.ByteArrayOp.call_of_withExacts`); a
call of a name that no declaration of `P` has is a call of `primitives` with the `Array` calls
(`Source.prim_of_closedCall_outside`); every object that a dropped local reads is a big number
(`Payload.mpz`) and `good` ties the source heap to a headed ghost, whose tie gives the header of
each big number (`CountedDropFrees.of_mpz`). It holds for every program.
-/
theorem countedFramedLocatedRecursiveOn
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
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    (incKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool},
        InvariantHolds invariant source →
          CertiLean.Runtime.Increment value count check false source later →
            InvariantHolds invariant later)
    (scalarKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr},
        InvariantHolds invariant source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            InvariantHolds invariant later)
    (usizeKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat},
        InvariantHolds invariant source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            InvariantHolds invariant later)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refined :
      CallsRefineOn pre (fun allocation state memory =>
          WithCounts 0 good allocation state memory ∧ within allocation state memory)
        program runtime projectionIds P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext
        callee.lowered.function R)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {drops tails : Bool}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails drops code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked code = true)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state ∧ (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun
              (ClightCallRunAt
                (fun allocation state memory =>
                  WithCounts 0 good allocation state memory ∧ within allocation state memory)
                program runtime projectionIds) P name
              function resultTyped arguments state finalState result) P functions R)
    (lets :
      ∀ declaration ∈ ContractLine.countedLets code,
        LetPreservesWith invariant { primitives with call := R } declaration)
    (callsPre :
      ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            InvariantHolds invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                arguments.toList values →
                pre name values source)
    (decs :
      drops = true → ∀ objectId ∈ countedDecIds code,
        (∃ ghost : MpzGhost,
          ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
            {memory : Memory.State},
            good allocation source memory → ghost.headed.Ties allocation source.heap memory) ∧
        KeepsDecrement good ∧ KeepsRelease good ∧
        (∀ {source : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
          {object : CertiLean.Runtime.HeapObject},
          InvariantHolds invariant source → source.read objectId = some (.heap address) →
            source.heap address = some object → ∃ value, object.payload = .mpz value) ∧
        ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
          {check : Bool},
          InvariantHolds invariant source → source.read objectId = some value →
            CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
              InvariantHolds invariant later)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (withinExisting :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state laterState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          within allocation state memory → within laterAllocation laterState laterMemory)
    (withinAssign :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state laterState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃composites : CompositeEnvironment⦄
        ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄ ⦃localType type : Clight.CType⦄
        ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄ ⦃value : Value⦄,
        targetLocals identifier = some (block, localType) →
          Memory.assignLocation composites type memory block offset bitfield value =
            some laterMemory →
          within allocation state memory → within allocation laterState laterMemory)
    (withinEntry :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          within allocation state memory)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [WithCounts 0 good]
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation)) :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] :=
  countedFramedLocatedRecursiveOnDrops
    checkedProgramInput baseContext_eq
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ withArrays => Or.inl (Or.inl (Or.inl withArrays)))
        (closed _ _ _ _ _ called))
    keeps keepsIncrement keepsStore keepsPreserve incKeeps scalarKeeps usizeKeeps refined arrays
    (TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
      (fun op _ _ _ _ withArrays => op.call_of_withArrayCalls withArrays) closed)
    (TableCallsRefineAt.of_closedCall
      (fun op _ _ _ _ withArrays =>
        Source.Model.ExactOp.call_of_withNatCalls (op := op) rfl (Or.inl withArrays))
      closed)
    (TableCallsRefineAt.of_closedCall
      (fun op _ _ _ _ withArrays =>
        Source.Model.ByteArrayOp.call_of_withExacts (op := op) rfl (Or.inl (Or.inl withArrays)))
      closed)
    (fun _ _ _ _ _ _ _ outside called =>
      Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
    ready line entries lets callsPre
    (fun dropping objectId member => CountedDropFrees.of_mpz (decs dropping objectId member))
    returnsReady placed reads valueTyped filled onceReads
    withinExisting withinAssign withinEntry fun allowed continuation argumentArray resultId _ =>
      (restarts allowed continuation argumentArray resultId).append_entryPremises _

/--
**The body simulation of the contract route with count steps.**

`CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` without invariant: every body certified at
`counted = true` that passes `ContractLine.checkCounted` simulates under the one entry premise
`WithCounts 0 good`, for every `good` with the laws of the tie (`TieKeeps`), of an increment
(`KeepsIncrementZero`), of a scalar store (`KeepsReplaceStore`) and of target activity that keeps
every block (`KeepsPreserveTarget`), whose typed calls refine under `WithCounts 0 good`, also from
the arguments that the C functions take (`entries`). It holds for every program.
-/
theorem countedFramedLocatedRecursive_at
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
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    (refined : CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name =>
          EntriesRun (ClightCallRunAt (WithCounts 0 good) program runtime projectionIds) P name)
        P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext
        callee.lowered.function R)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells false false code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCounted excluded checked code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] :=
  countedFramedLocatedRecursiveOn checkedProgramInput baseContext_eq closed keeps keepsIncrement
    keepsStore keepsPreserve (invariant := none) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) (within := fun _ _ _ => True)
    (CallsRefineAt.on (pre := fun _ _ _ => True) refined).and_true arrays ready line
    (entries.imp fun _ _ _ _ _ _ _ run _ =>
      run.imp fun _ ran =>
        ran.of_good (fun _ _ _ holds => holds.1) fun _ _ _ holds => ⟨holds, trivial⟩)
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun dropping => nomatch dropping)
    returnsReady placed reads valueTyped filled onceReads (by intros; trivial) (by intros; trivial)
    (by intros; trivial)

end CalleeBodyReadyWith

end CountedRoute

end CertiLean.CompCert.V318.Concrete.Runtime
