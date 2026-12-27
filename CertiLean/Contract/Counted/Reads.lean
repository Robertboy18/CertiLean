/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Drops
public import CertiLean.Contract.Counted.ReadPrefix
public import CertiLean.Contract.Counted.Shaped

/-!
# Calls of bodies with checked drops after a prefix of field reads

`ClightCallRunBetween.of_locatedRecursiveOn`: the internal call of a generated function whose body
simulation runs on the states of an invariant under a list of entry premises, between a premise
`pre` of the caller and a fact `post` after the return. The entry premises need hold only at the
entry of the callee, so a body may use one of them (`ScalarHeapReady` for field reads) before steps
that do not keep it.

`DropsKeeps.readsCallRunNats`: `DropsKeeps.callRunNats` for a body whose field reads of
`ScalarPrefix.readCheck` in front (`ContractLine.readPrefix_spine`) are followed by a rest
`ContractLine.readPrefixRest callee.code` certified at `counted = true` with checked drops: the call
runs from every caller world of `WithCounts 0 good` and `ScalarHeapReady` to one of
`WithCounts 0 good`. `DropsKeeps.readsDropsCallRunNats` is the same with the big numbers of the
drops and of the calls of the module. The rest has the decrements of the body
(`countedDecIds_readPrefixRest`), and a body is free of `del` when its rest is
(`ContractLine.delFree_of_readPrefixRest`). The results hold for every program, callee and body.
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
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

/--
**The internal call of a generated function between two predicates of the memory, whose body
simulation runs on the states of an invariant under a list of entry premises.**

When the body `callee.code` has a located recursive simulation called with `stop` on the source
states of `invariant`, at the entry premises `premises` and the result relation
`ResultRelationAt premise`, at the roots of every caller world of `pre` (`recursive`), when
`invariant` holds at the entry state of the callee from a caller world of `pre` (`entryInvariant`),
every member of `premises` holds at the entry of the callee after every world extension and memory
change that keeps every existing block of a caller world of `pre` (`entryPremise`), and `premise`
at the final world, state and memory of the body gives `post` at
`Source.Model.leave state bodyState` (`finalPost`), the call of `callee.lowered.function` has a
`ClightCallRunBetween pre post` on the arguments of the parameters that are not void
(`nonvoidEntries`). The proof is that of `ClightCallRunAt.of_locatedRecursiveOn_warm`, with the
premises taken together by `withEntryPremises_iff`. The members of `premises` hold at the entry
only. For every program, runtime, primitives and callee.
-/
theorem ClightCallRunBetween.of_locatedRecursiveOn
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {pre post premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {premises : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    {invariant : CertiLean.Runtime.State → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        pre allocation state memory →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩)
            (some invariant) program runtime primitives projectionIds callee.directContext
            callee.lowered .stop .stop entryLocals rootAllocation JoinEnv.empty
            (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
              (ResultRelationAt premise program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code [] none premises)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryInvariant :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        pre allocation state memory → invariant entryState)
    (entryPremise :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        pre allocation state memory → allocation.Extends laterAllocation →
        memory.PreservesExistingBlocks laterMemory →
        ∀ held ∈ premises, held laterAllocation entryState laterMemory)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (finalPost :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        premise allocation bodyState memory →
          post allocation (Source.Model.leave state bodyState) memory) :
    ClightCallRunBetween pre post program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid related casted
  obtain ⟨entryLocals, entryTemps, entryMemory, entryAllocation, entry, preservation, fresh,
      entryExtension, ⟨root⟩⟩ :=
    callee.locatedRoot bound relation related casted
  obtain ⟨certificate⟩ :=
    root.body_of_located callee.joinPoints fun located =>
      withEntryPremises_iff.mp
        ((recursive reserved allocation memory holds entryLocals
          ⟨allocator program runtime, _, _, entryTemps, entryMemory, entry⟩
          entryAllocation entryExtension)
          reservedValid
          (relation.avoidsReserved_of_extends reservedValid entryExtension)
          (by
            rw [relation.targetNext_eq]
            exact BlockEmbedding.Extends.targetBound entryExtension)
          (fun lookup isReserved =>
            Nat.lt_irrefl _
              (Nat.lt_of_lt_of_le (reservedValid _ isReserved) (fresh ⟨_, _, lookup⟩)))
          located)
        (entryPremise relation holds entryExtension preservation) typed
        (entryInvariant relation holds)
        (BlockAllocation.Extends.refl _)
        (preservation.preservesReservedBlocks reservedValid)
        execution
  obtain ⟨traces, steps⟩ := certificate.internalExecution callee.outerEmpty entry
  have resultRelated := certificate.resultRelated
  generalize certificate.recursive.simulation.targetState = target at steps resultRelated
  cases target with
  | returning resultValue returnContinuation finalMemory =>
      obtain ⟨⟨⟨continuation_eq, -⟩, returned⟩, frame, typed⟩ := resultRelated
      simp only [ClightSemantics.Continuation.callContinuation] at continuation_eq
      subst continuation_eq
      obtain ⟨finalAllocation, extension, final, valueRelated, finalPremise⟩ :=
        returned _ _ _ _ _ rfl rfl
      have callerExtension : allocation.Extends finalAllocation := entryExtension.trans extension
      exact
        ⟨resultValue, finalMemory, finalAllocation, _,
          steps.callReturn (some temporary) caller callerLocals callerTemps continuation,
          callerExtension, frame _ _ _ rfl,
          AllocationStateRelation.leave
            { final with
              avoidsReserved := relation.avoidsReserved_of_extends reservedValid callerExtension }
            state,
          finalPost finalPremise, valueRelated, typed _ _ rfl⟩
  | _ =>
      obtain ⟨⟨impossible, -⟩, -⟩ := resultRelated
      cases impossible

/--
**The internal call of a generated function whose body reads fields and then has checked drops,
from `WithCounts 0 good` and `ScalarHeapReady` to `WithCounts 0 good`.**

`DropsKeeps.callRunNats` at the projection identifiers of the generated-main inline header for a
body `callee.code` whose field reads of `ScalarPrefix.readCheck` in front keep `invariant` (`reads`)
and whose rest `ContractLine.readPrefixRest callee.code` is certified at `counted = true`
(`bodyReady`) with the checked drops of `ContractLine.checkCountedWith` (`line`). The rest is
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops` at drops of big numbers
(`CountedDropFrees.of_mpz`) under the entry premise `WithCounts 0 good`, the field reads are
`ScalarPrefix.recursive` over `ContractLine.readPrefix_spine` under the entry premises
`WithCounts 0 good` and `ScalarHeapReady` (`LocatedRecursiveWith.append_entryPremises`); both
survive the `let` assignments when `good` does (`letKeeps`, `KeepsLetAssign.withCounts`,
`ScalarHeapReady.keepsLetAssign`). The call then runs from every caller world of `WithCounts 0 good`
and `ScalarHeapReady` to one of `WithCounts 0 good` (`ClightCallRunBetween.of_locatedRecursiveOn`);
`ScalarHeapReady` is needed at the entry only, since the steps after the reads need not keep it.
`certificate`, `composites_eq`, `getters`, `functionNames`, `compatibility` and `littleEndian` are
the premises of the field reads in `ScalarPrefix.recursive`. For every program, callee and body.
-/
theorem DropsKeeps.readsCallRunNats
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps Program.GeneratedMainInlineHeader.identifiers.projection good)
    (letKeeps : KeepsLetAssign good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (littleEndian : primitives.byteOrder = .little)
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P primitives functions callee
        true [] [] false drops (ContractLine.readPrefixRest callee.code))
    {checked : List (Decl .impure)} {excluded : List Name}
    (line :
      ContractLine.checkCountedWith drops excluded checked
        (ContractLine.readPrefixRest callee.code) = true)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        @Source.closedCall (CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.withNatCalls.call Source.Model.enter Source.Model.leave
          name arguments state finalState result)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P primitives callee.directContext
        callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P primitives
        callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {invariant : CertiLean.Runtime.State → Prop}
    (reads :
      ∀ declaration : LetDecl .impure, ScalarPrefix.readCheck declaration = true →
        LetPreserves invariant { primitives with call := R } declaration)
    (dropsBig :
      ∀ {source : CertiLean.Runtime.State}, invariant source →
        source.DropsBig (countedDecIds (ContractLine.readPrefixRest callee.code)))
    (incKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool}, invariant source →
          CertiLean.Runtime.Increment value count check false source later → invariant later)
    (scalarKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr}, invariant source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            invariant later)
    (usizeKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat}, invariant source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            invariant later)
    (decKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {check : Bool}, invariant source →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            invariant later)
    (lets :
      ∀ declaration ∈ ContractLine.countedLets (ContractLine.readPrefixRest callee.code),
        LetPreserves invariant { primitives with call := R } declaration)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      CallsRefineOn pre (WithCounts 0 good) program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt (WithCounts 0 good) program
              runtime Program.GeneratedMainInlineHeader.identifiers.projection) P name function
              resultTyped arguments state finalState result)
        P functions R)
    (callsPre :
      ∀ declaration ∈ ContractLine.countedLets (ContractLine.readPrefixRest callee.code),
        ∀ name arguments, declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                arguments.toList values →
                pre name values source)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entered : state.HeapBelowNext → invariant entryState)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunBetween
      (fun allocation state memory =>
        WithCounts 0 good allocation state memory ∧ ScalarHeapReady allocation state memory)
      (WithCounts 0 good) program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  have boundHeap : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  have boundCall :=
    (Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans bound
  have premiseKeeps :
      ∀ premise ∈ [WithCounts 0 good, ScalarHeapReady], KeepsLetAssign premise := by
    intro premise member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact KeepsLetAssign.withCounts letKeeps 0
    · exact ScalarHeapReady.keepsLetAssign
  exact
    ClightCallRunBetween.of_locatedRecursiveOn callee (primitives := { primitives with call := R })
      (invariant := invariant) (premises := [WithCounts 0 good, ScalarHeapReady])
      (fun _ _ _ _ _ _ _ _ =>
        ScalarPrefix.recursive certificate composites_eq getters functionNames compatibility
          littleEndian (List.mem_cons_of_mem _ (List.mem_singleton_self _)) premiseKeeps
          (ContractLine.readPrefix_spine (joinReady := fun _ _ => True) reads callee.code)
          (LocatedRecursiveWith.append_entryPremises [ScalarHeapReady]
            (CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops checkedProgramInput
              baseContext_eq (invariant := some invariant)
              (fun _ _ _ _ _ called =>
                Source.closedCall_of_le (fun _ _ _ _ _ withNats => Or.inl (Or.inl withNats))
                  (closed _ _ _ _ _ called))
              keeps.keeps keeps.increment keeps.replaceStore keeps.preserveTarget incKeeps
              scalarKeeps usizeKeeps (within := fun _ _ _ => True) refined.and_true arrays nats
              (TableCallsRefineAt.of_closedCall
                (fun op _ _ _ _ withNats =>
                  Source.Model.ExactOp.call_of_withNatCalls (op := op) rfl withNats)
                closed)
              (TableCallsRefineAt.of_closedCall
                (fun op _ _ _ _ withNats =>
                  Source.Model.ByteArrayOp.call_of_withExacts (op := op) rfl (Or.inl withNats))
                closed)
              rows bodyReady line
              (entries.imp fun _ _ _ _ _ _ _ ran held =>
                (ran held.1).imp fun _ run => run.of_good (fun _ _ _ holds => holds.1)
                  fun _ _ _ holds => ⟨holds, trivial⟩)
              lets callsPre
              (fun _ _ member =>
                CountedDropFrees.of_mpz ⟨⟨ghost, ties⟩, keeps.decrement, keeps.release,
                  fun holds read lookup => (dropsBig holds member read).2 lookup,
                  fun holds _ decrement => decKeeps holds decrement⟩)
              (ContractLine.readPrefixRest_returnsReady callee.returnTypesReady)
              (StaticValues.placed_nil _ (fun _ => .erased) _ _ _) (fun _ static => nomatch static)
              (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
              (fun _ cell => nomatch cell) (by intros; trivial) (by intros; trivial)
              (by intros; trivial))))
      boundCall
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      (fun _ _ _ relation _ => entered relation.sourceWellFormed.heapBelowNext)
      (fun _ _ _ _ _ relation both extension preserved held member => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact ⟨both.1.1.of_bindParams relation bound extension preserved,
            keeps.keeps.heap (keeps.keeps.preserve both.1.2 relation extension preserved)
              boundHeap⟩
        · unfold ScalarHeapReady
          rw [boundHeap]
          exact ScalarHeapReady.keepsPreserveTarget relation extension preserved both.2)
      execution (fun _ _ both => ⟨both.1, keeps.keeps.heap both.2 rfl⟩)

/-- A field read that `ScalarPrefix.readCheck` accepts binds a scalar (`ScalarProjection`,
`USizeProjection`), never a heap object, so it is a `BigLet` at every list of locals and over every
primitives. -/
theorem ScalarPrefix.readCheck_bigLet {primitives : CertiLean.Runtime.Primitives}
    {drops : List FVarId} {declaration : LetDecl .impure}
    (checked : ScalarPrefix.readCheck declaration = true) :
    CertiLean.Runtime.BigLet primitives drops declaration := by
  have scalarResult :
      ∀ {state later : (CertiLean.Runtime.model primitives).State} {type : Expr}
        {letValue : LetValue .impure} {value : (CertiLean.Runtime.model primitives).Value},
        EvalLet (CertiLean.Runtime.model primitives) state type letValue later value →
        ((∃ wordIndex offset objectId, letValue = .sproj wordIndex offset objectId) ∨
          ∃ index objectId, letValue = .uproj index objectId) →
        ∀ address, value ≠ .heap address := by
    intro _ _ _ _ _ evaluation shape _ heap
    cases evaluation with
    | scalarProjection _ projection =>
        cases projection
        cases heap
    | usizeProjection _ projection =>
        cases projection
        cases heap
    | _ => rcases shape with ⟨_, _, _, shape⟩ | ⟨_, _, shape⟩ <;> cases shape
  intro _ _ _ _ _ _ _ evaluation _ _ heap
  refine absurd heap (scalarResult evaluation ?_ _)
  unfold ScalarPrefix.readCheck at checked
  split at checked
  · rename_i valueShape
    exact .inl ⟨_, _, _, valueShape⟩
  · rename_i valueShape
    exact .inr ⟨_, _, valueShape⟩
  · cases checked

/--
**The call of a body that reads fields and then has checked drops refines from big arguments at
the locals that it drops or passes on, from `WithCounts 0 good` and `ScalarHeapReady` to
`WithCounts 0 good`.**

`DropsKeeps.dropsCallRunNats` for a body `callee.code` whose field reads of
`ScalarPrefix.readCheck` in front are followed by a rest `ContractLine.readPrefixRest callee.code`
with the premises of `DropsKeeps.dropsCallRunNats` at the projection identifiers of the
generated-main inline header: it is `DropsKeeps.readsCallRunNats` at the invariant
`State.HeapBelowNext ∧ State.DropsBig (countedDecIds rest ++ ids)` of
`DropsKeeps.dropsCallRunNats`, which every field read keeps, since it binds a scalar
(`ScalarPrefix.readCheck_bigLet`, `State.DropsBig.letPreserves_bigLet`). For every program,
callee and body.
-/
theorem DropsKeeps.readsDropsCallRunNats
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps Program.GeneratedMainInlineHeader.identifiers.projection good)
    (letKeeps : KeepsLetAssign good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (littleEndian : primitives.byteOrder = .little)
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P primitives functions callee
        true [] [] false drops (ContractLine.readPrefixRest callee.code))
    {checked : List (Decl .impure)} {excluded : List Name}
    (line :
      ContractLine.checkCountedWith drops excluded checked
        (ContractLine.readPrefixRest callee.code) = true)
    (primitivesKeep : primitives.KeepsBig)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        @Source.closedCall (CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.withNatCalls.call Source.Model.enter Source.Model.leave
          name arguments state finalState result)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P primitives callee.directContext
        callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P primitives
        callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {ids : List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ declaration ∈ ContractLine.countedLets (ContractLine.readPrefixRest callee.code),
        CertiLean.Runtime.BigLet { primitives with call := R }
          (countedDecIds (ContractLine.readPrefixRest callee.code) ++ ids) declaration)
    (refined :
      CallsRefineOn pre (WithCounts 0 good) program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt (WithCounts 0 good) program
              runtime Program.GeneratedMainInlineHeader.identifiers.projection) P name function
              resultTyped arguments state finalState result)
        P functions R)
    (calls :
      CallArgumentsPre pre (countedDecIds (ContractLine.readPrefixRest callee.code) ++ ids)
        (ContractLine.readPrefixRest callee.code))
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (big :
      state.BigParams (countedDecIds (ContractLine.readPrefixRest callee.code) ++ ids)
        callee.declaration.params.toList arguments)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunBetween
      (fun allocation state memory =>
        WithCounts 0 good allocation state memory ∧ ScalarHeapReady allocation state memory)
      (WithCounts 0 good) program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  have bigKeep := primitivesKeep.closedCall primitivesKeep.withArrayCalls.withNatCalls.call free
    closed
  keeps.readsCallRunNats letKeeps ties checkedProgramInput baseContext_eq certificate composites_eq
    getters functionNames compatibility littleEndian bodyReady line closed arrays nats rows
    (invariant := fun source =>
      source.HeapBelowNext ∧
        source.DropsBig (countedDecIds (ContractLine.readPrefixRest callee.code) ++ ids))
    (fun _ checked =>
      CertiLean.Runtime.State.DropsBig.letPreserves_bigLet bigKeep
        (ScalarPrefix.readCheck_bigLet checked))
    (fun holds _ member => holds.2 (List.mem_append_left _ member))
    (fun holds step => step.keepsBigBelow.dropsBig holds)
    (fun holds set => set.keepsBigBelow.dropsBig holds)
    (fun holds set => set.keepsBigBelow.dropsBig holds)
    (fun holds decrement => decrement.keepsBigBelow.dropsBig holds)
    (fun declaration member =>
      CertiLean.Runtime.State.DropsBig.letPreserves_bigLet bigKeep (bigLets declaration member))
    refined entries
    (fun _ member _ _ value_eq _ _ holds => calls _ member _ _ value_eq holds.2)
    typed bound
    (fun bounded =>
      CertiLean.Runtime.State.DropsBig.of_enter_bindParams
        (primitives := { primitives with call := R })
        ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
          bound)
        bounded big)
    execution

/-- The laws of `DropsKeeps.readsCallRunNats` on `good` hold at the tie of every framed ghost
(`MpzGhost.Framed.dropsKeeps`, `MpzGhost.Framed.keepsLetAssign`). -/
example {ghost : MpzGhost} (framed : ghost.Framed)
    (projectionIds : ProjectionHeaderClight.Identifiers) (entry : BlockAllocation) :
    DropsKeeps projectionIds (MpzTied ghost entry) ∧ KeepsLetAssign (MpzTied ghost entry) :=
  ⟨framed.dropsKeeps projectionIds entry, framed.keepsLetAssign entry⟩

/-- The rest after the field reads in front of a body has the nonpersistent decrements of the
body: the reads are `let`s (`countedDecIds`). -/
theorem countedDecIds_readPrefixRest :
    ∀ code : Code .impure,
      countedDecIds (ContractLine.readPrefixRest code) = countedDecIds code
  | .let declaration next => by
      simp only [ContractLine.readPrefixRest]
      split
      · exact (countedDecIds_readPrefixRest next).trans rfl
      · rfl
  | .fun .. | .jp .. | .jmp .. | .cases .. | .return .. | .unreach .. | .oset .. | .setTag ..
  | .inc .. | .dec .. | .del .. | .sset .. | .uset .. => rfl

/-- A body is free of `del` when the rest after its field reads in front is: the reads are
`let`s (`DelFree.let`). -/
theorem ContractLine.delFree_of_readPrefixRest :
    ∀ {code : Code .impure}, CertiLean.DelFree (ContractLine.readPrefixRest code) →
      CertiLean.DelFree code
  | .let declaration next, free => by
      simp only [ContractLine.readPrefixRest] at free
      split at free
      · exact .let (ContractLine.delFree_of_readPrefixRest free)
      · exact free
  | .fun .., free | .jp .., free | .jmp .., free | .cases .., free | .return .., free
  | .unreach .., free | .oset .., free | .setTag .., free | .inc .., free | .dec .., free
  | .del .., free | .sset .., free | .uset .., free => free

end CertiLean.CompCert.V318.Concrete.Runtime
