/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.ResetReuseEntry

/-!
# The covered run of a `resetjp` block whose body is a reuse switch

Lean's reset and reuse expansion of an owned discriminant `x` declares the join point
`jp resetjp t f := (jp reusejp z := body; cases f ...)` and continues with the switch
`let c := isShared x; cases c` that `Source.Ownership.resetSwitchOf?` reads. The fast arm
`(let u := oproj[i] x; dec u)*; jmp resetjp x c` releases the fields at the indices of `released`
and passes the cell of `x` as the token `t`; the slow arm `(inc y)*; dec x; jmp resetjp ◾ c`
increments the locals `masked` that hold the other fields and passes the erased value. In the body
of `resetjp`, the switch `cases f` that `Source.Ownership.reuseSwitchOf?` reads either stores into
the token cell (`f = 0`) or allocates a new constructor (`f = 1`), and both arms jump to `reusejp`.
The facts at the entry of the body of `resetjp` (`ResetReuseEntryHeldCells`, `ResetLets`) and their
steps are in `CertiLean.Simulation.Concrete.Heap.ResetReuseEntry`.

* `LocatedEntryRelation.countedResetLetsCellsRecursive` runs the `let`s of `ResetLets` under the
  counted simulation at open cells, at the literal premises `ResetLiterals` when one of them binds a
  literal or a boxed scalar; `LocatedEntryRelation.countedResetLetsCellsRecursiveWith` is its form
  at a further entry premise that the steps keep; `LocatedEntryRelation.countedResetLetsRecursive`
  is its case at no open cell.
* `ResetCellsFact.constructorAway`: a constructor `let` with a runtime field changes no read of a
  local and no object at an open reuse cell, and its value is the next address.
* `LocatedEntryRelation.countedHeldReuseJoinKeptRecursive`: the reuse block
  `jp reusejp z := body; cases f ...` has a counted simulation at `ResetReuseEntryHeldCells` of
  the owned locals `held` and the open reuse cells `cells` of enclosing reset blocks, each named by
  a frame value, and a fact `keep` of the enclosing blocks that the steps of the reuse arms keep,
  from `headroom`, when the body of `reusejp` has one at `ResetCellsFact frame (z :: rest) cells []`
  and a fact `bodyKeep` that the write to `z` of a heap value whose object is counted gives from
  `keep`; `LocatedEntryRelation.countedHeldReuseJoinCountedRecursive` is its case at no open cell,
  the fact `True` and the body fact `State.CountedAt z`, at `ResetReuseEntryHeld` and
  `CoveredFact frame (z :: rest)`; `LocatedEntryRelation.countedHeldReuseJoinCountedRecursiveWith`
  is that case at a further entry premise that the steps of the reuse arms keep.

The run of the whole block, from the reset switch to the body of `resetjp`, is in
`CertiLean.Simulation.Concrete.Heap.CoveredResetEntry`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
/--
**The constructor `let`s at the entry of a reset block's body at open cells, at a further entry
premise.** `LocatedEntryRelation.countedResetLetsCellsRecursive` with one further entry premise
`extra` on the world, the source state and the target memory, for every program, frame, list of
`let`s and runtime that includes the constructor layer: the `let`s extend a simulation of `inner`
under `CountsReady headroom`, the open-cells fact of `masked' ++ owned'` and `extra` to one of the
`let`s followed by `inner` under `CountsReady headroom`, the open-cells fact of `masked ++ owned`
and `extra`, when `extra` survives a `let` run as a call that preserves every existing block
followed by the assignment of a local block (`extraLetAssign`, `KeepsLetAssign`; the literal, scalar
literal and boxed scalar `let`s) and the constructor step of every constructor `let` of `lets`
(`extraConstructor`, the further transport of `countedReferenceConstructorLetRecursiveScalar`,
which may use the scalar heap relation that the step keeps for a constructor with no `size_t` field
and fewer than eight scalar bytes). The steps are those of
`LocatedEntryRelation.countedResetLetsCellsRecursive`, in their forms with a further entry premise
(`countedReferenceConstructorLetRecursiveScalar`, `countedNaturalLetRecursiveWith`,
`countedScalarLiteralLetRecursiveWith`, `countedBoxedScalarLetRecursiveWith`).
-/
theorem LocatedEntryRelation.countedResetLetsCellsRecursiveWith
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {cells : List CertiLean.Runtime.Address}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31) (extraLetAssign : KeepsLetAssign extra)
    {frame : List CertiLean.Runtime.Value} {size : Nat} {token flag : FVarId}
    {inner : Code .impure} {lets : List (LetDecl .impure)}
    {masked owned masked' owned' made : List FVarId} {indices indices' : List Nat}
    (chain : ResetLets directContext token flag lets masked indices owned masked' indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (extraConstructor :
      ∀ {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)},
        declaration ∈ lets → declaration.value = .ctor info arguments →
        ∀ {allocation laterAllocation : BlockAllocation} {targetMemory laterMemory : Memory.State}
          {sourceState evaluatedState : CertiLean.Runtime.State}
          {values : List CertiLean.Runtime.Value} {value : CertiLean.Runtime.Value},
          sourceState.allocateConstructor info values = (evaluatedState, value) →
            allocation.Extends laterAllocation →
            (∀ address found, sourceState.heap address = some found →
              address < allocation.sourceNext ∧
                targetMemory.PreservesReservedBlocks
                  (fun block => block = allocation.embedding address) laterMemory) →
            (∃ reserved, AllocationStateRelation projectionIds reserved allocation sourceState
              targetMemory) →
            (info.usize = 0 → info.ssize < 8 →
              EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
                  targetMemory →
                EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
                  ((Runtime.model primitives).write evaluatedState declaration.fvarId value).heap
                  laterMemory) →
            extra allocation sourceState targetMemory →
              extra laterAllocation
                ((Runtime.model primitives).write evaluatedState declaration.fvarId value)
                laterMemory)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    (innerRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        inner clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ state _ => ResetReuseEntryHeldCells directContext frame
            (masked' ++ owned') masked' indices' size token flag cells state ∧
            ∀ id ∈ (lets.map (·.fvarId)).reverseAux made, state.CountedAt id, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (lets.foldr (fun declaration code => .let declaration code) inner) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ state _ => ResetReuseEntryHeldCells directContext frame
          (masked ++ owned) masked indices size token flag cells state ∧
          ∀ id ∈ made, state.CountedAt id, extra]) := by
  induction chain generalizing made with
  | nil => exact innerRecursive
  | cons valueShape arguments_eq reference objectTypes reorder keptMasked lengths fresh tokenFresh
      flagFresh _ restRecursive =>
      exact
        countedReferenceConstructorLetRecursiveScalar includes checkedProgramInput
          directContext_eq functionNames setterHeader valueShape reference room
          (fact := fun state => _ ∧ ∀ id ∈ made, state.CountedAt id)
          (fun holds typed evaluation =>
            And.intro
              ((ResetReuseEntryHeldCells.constructorLet valueShape arguments_eq reference
                objectTypes reorder keptMasked (fun _ => lengths) fresh
                (fun other member => fresh other (List.mem_append_left _ member)) tokenFresh
                flagFresh named holds.1 typed evaluation).perm List.perm_middle.symm)
              (ResetLets.countedAt_constructorLet valueShape reference holds.2 evaluation))
          (extraConstructor (List.mem_cons_self ..) valueShape)
          (restRecursive (made := _) (fun declaration member => literals declaration
            (List.mem_cons_of_mem _ member))
            (fun member => extraConstructor (List.mem_cons_of_mem _ member)) innerRecursive)
  | natural valueShape range objectType fresh tokenFresh flagFresh _ restRecursive =>
      obtain ⟨literalRefinement, ⟨literalHeader⟩⟩ :=
        (literals _ (List.mem_cons_self ..)).1 _ valueShape
      exact
        LocatedEntryRelation.countedNaturalLetRecursiveWith (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ literalHeader literalRefinement
          valueShape range objectType
          (fun holds evaluation =>
            ⟨ResetReuseEntryHeldCells.naturalLet literalRefinement valueShape range fresh
              tokenFresh flagFresh holds.1 evaluation,
              ResetLets.countedAt_naturalLet literalRefinement valueShape range holds.2
                evaluation⟩)
          (fun located edge kept =>
            extraLetAssign located.entry.invariant.state.runtime
              edge.child.entry.invariant.state.runtime (CertiLean.Runtime.State.write_heap _ _ _)
              edge.execution.targetExecution.allocationExtension
              edge.execution.targetExecution.callPreservation
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult kept)
          (restRecursive (made := _) (fun declaration member => literals declaration
            (List.mem_cons_of_mem _ member))
            (fun member => extraConstructor (List.mem_cons_of_mem _ member)) innerRecursive)
  | scalar valueShape scalarLiteral localScalar fresh tokenFresh flagFresh _ restRecursive =>
      obtain ⟨literalRefinement, -⟩ := (literals _ (List.mem_cons_self ..)).1 _ valueShape
      exact
        LocatedEntryRelation.countedScalarLiteralLetRecursiveWith (certified := certified)
          ⟨directContext_eq⟩ literalRefinement valueShape scalarLiteral
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              scalarLiteralLet_unheaped literalRefinement valueShape scalarLiteral evaluation
            exact ⟨(holds.1.writeOwned fresh
              (fun other member => fresh other (List.mem_append_left _ member)) tokenFresh
              flagFresh unheaped fun _ lookup => localScalar _ lookup).perm List.perm_middle.symm,
              CertiLean.Runtime.State.CountedAt.cons_write holds.2
                (CertiLean.Runtime.State.CountedAt.write_unheaped unheaped)⟩)
          (fun located edge kept =>
            extraLetAssign located.entry.invariant.state.runtime
              edge.child.entry.invariant.state.runtime (CertiLean.Runtime.State.write_heap _ _ _)
              (BlockAllocation.Extends.refl _) (Memory.State.PreservesExistingBlocks.refl _)
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment kept)
          (restRecursive (made := _) (fun declaration member => literals declaration
            (List.mem_cons_of_mem _ member))
            (fun member => extraConstructor (List.mem_cons_of_mem _ member)) innerRecursive)
  | boxed valueShape fit objectType fresh tokenFresh flagFresh _ restRecursive =>
      exact
        LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ ⟨setterHeader⟩
          ((literals _ (List.mem_cons_self ..)).2 _ valueShape) valueShape fit objectType
          (fun holds evaluation => by
            obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
            exact ⟨(holds.1.writeOwned fresh
              (fun other member => fresh other (List.mem_append_left _ member)) tokenFresh
              flagFresh (by nofun) fun same _ => by cases same).perm List.perm_middle.symm,
              CertiLean.Runtime.State.CountedAt.cons_write holds.2
                (CertiLean.Runtime.State.CountedAt.write_unheaped (by nofun))⟩)
          (fun located edge kept =>
            extraLetAssign located.entry.invariant.state.runtime
              edge.child.entry.invariant.state.runtime (CertiLean.Runtime.State.write_heap _ _ _)
              edge.execution.targetExecution.allocationExtension
              edge.execution.targetExecution.callPreservation
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult kept)
          (restRecursive (made := _) (fun declaration member => literals declaration
            (List.mem_cons_of_mem _ member))
            (fun member => extraConstructor (List.mem_cons_of_mem _ member)) innerRecursive)

section ResetLets

variable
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}

/--
**The constructor `let`s at the entry of a reset block's body at open cells.** The constructor
`let`s `lets` of `ResetLets directContext token flag lets masked indices owned masked' indices'
owned'` extend a counted simulation of their continuation `inner` at `ResetReuseEntryHeldCells` of
`masked' ++ owned'`, `masked'`, `indices'` and the open reuse cells `cells` of enclosing reset
blocks to one of `lets` followed by `inner` at `ResetReuseEntryHeldCells` of `masked ++ owned`,
`masked`, `indices` and `cells`, at the same headroom, result relation, execution continuation,
lexical root `root` and Clight tail `clightTail`, for every frame, size of the reuse cell, list of
cells, each named by a frame value (`named`), and runtime that includes the constructor layer, when
the count `1` of each new object has room for increments by `headroom` (`room`) and the literal
premises hold if a `let` binds a literal or a boxed scalar (`literals`). It is
`LocatedEntryRelation.countedResetLetsCellsRecursiveWith` at the further entry premise `True`. Each
constructor `let` is the counted constructor step with the transport
`ResetReuseEntryHeldCells.constructorLet`; each literal `let` is the counted literal step
(`countedNaturalLetRecursive`) with the transport `ResetReuseEntryHeldCells.naturalLet`; each scalar
literal `let` is the counted scalar literal step (`countedScalarLiteralLetRecursive`) with the
transport `ResetReuseEntryHeldCells.writeOwned`; each boxed scalar `let` is the counted boxed scalar
step (`countedBoxedScalarLetRecursive`, at the box view of `setterHeader`) with the transport
`ResetReuseEntryHeldCells.writeOwned`, as the value is the tagged index
(`BoxedScalarValue.evalLet_result`).
-/
theorem LocatedEntryRelation.countedResetLetsCellsRecursive
    {cells : List CertiLean.Runtime.Address}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    {frame : List CertiLean.Runtime.Value} {size : Nat} {token flag : FVarId}
    {inner : Code .impure} {lets : List (LetDecl .impure)}
    {masked owned masked' owned' made : List FVarId} {indices indices' : List Nat}
    (chain : ResetLets directContext token flag lets masked indices owned masked' indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    (innerRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (fun state => ResetReuseEntryHeldCells directContext frame (masked' ++ owned') masked'
          indices' size token flag cells state ∧
          ∀ id ∈ (lets.map (·.fvarId)).reverseAux made, state.CountedAt id) inner root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (fun state => ResetReuseEntryHeldCells directContext frame (masked ++ owned) masked indices
        size token flag cells state ∧ ∀ id ∈ made, state.CountedAt id)
      (lets.foldr (fun declaration code => .let declaration code) inner) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (LocatedEntryRelation.countedResetLetsCellsRecursiveWith includes checkedProgramInput
      directContext_eq functionNames setterHeader room (extra := fun _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ => trivial) chain literals (by intros; trivial) named
      (LocatedRecursiveWith.withTrue_iff.mpr innerRecursive))

/--
**The constructor `let`s at the entry of a reset block's body, with their locals counted, at a
further entry premise.** `LocatedEntryRelation.countedResetLetsCountedRecursive` with one further
entry premise `extra` on the world, the source state and the target memory, for every program,
frame, list of `let`s and runtime that includes the constructor layer, when `extra` survives a `let`
run as a call that preserves every existing block followed by the assignment of a local block
(`extraLetAssign`, `KeepsLetAssign`) and the constructor step of every constructor `let` of `lets`
(`extraConstructor`, as in `LocatedEntryRelation.countedResetLetsCellsRecursiveWith`): the case of
no open cell and no counted local before the `let`s of
`LocatedEntryRelation.countedResetLetsCellsRecursiveWith` at the owned locals `masked ++ owned`.
-/
theorem LocatedEntryRelation.countedResetLetsCountedRecursiveWith
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31) (extraLetAssign : KeepsLetAssign extra)
    {frame : List CertiLean.Runtime.Value} {size : Nat} {token flag : FVarId}
    {inner : Code .impure} {lets : List (LetDecl .impure)}
    {masked owned masked' owned' : List FVarId} {indices indices' : List Nat}
    (chain : ResetLets directContext token flag lets masked indices owned masked' indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (extraConstructor :
      ∀ {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)},
        declaration ∈ lets → declaration.value = .ctor info arguments →
        ∀ {allocation laterAllocation : BlockAllocation} {targetMemory laterMemory : Memory.State}
          {sourceState evaluatedState : CertiLean.Runtime.State}
          {values : List CertiLean.Runtime.Value} {value : CertiLean.Runtime.Value},
          sourceState.allocateConstructor info values = (evaluatedState, value) →
            allocation.Extends laterAllocation →
            (∀ address found, sourceState.heap address = some found →
              address < allocation.sourceNext ∧
                targetMemory.PreservesReservedBlocks
                  (fun block => block = allocation.embedding address) laterMemory) →
            (∃ reserved, AllocationStateRelation projectionIds reserved allocation sourceState
              targetMemory) →
            (info.usize = 0 → info.ssize < 8 →
              EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
                  targetMemory →
                EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
                  ((Runtime.model primitives).write evaluatedState declaration.fvarId value).heap
                  laterMemory) →
            extra allocation sourceState targetMemory →
              extra laterAllocation
                ((Runtime.model primitives).write evaluatedState declaration.fvarId value)
                laterMemory)
    (innerRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        inner clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ state _ => ResetReuseEntry directContext frame owned'
            masked' indices' size token flag state ∧
            ∀ id ∈ lets.map (·.fvarId), state.CountedAt id, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (lets.foldr (fun declaration code => .let declaration code) inner) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ state _ => ResetReuseEntry directContext frame owned masked
          indices size token flag state, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds
  refine LocatedEntryRelation.countedResetLetsCellsRecursiveWith (made := []) includes
    checkedProgramInput directContext_eq functionNames setterHeader room extraLetAssign chain
    literals extraConstructor (fun _ member => absurd member List.not_mem_nil) ?_ reservedValid
    rootAvoids rootBelow localsUnreserved located counts
    ⟨holds, fun _ member => absurd member List.not_mem_nil⟩
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds
  exact innerRecursive reservedValid rootAvoids rootBelow localsUnreserved located counts
    ⟨holds.1,
      fun id member => holds.2 id (by simpa [List.reverseAux_eq] using member)⟩

section Counted

/-! The two theorems below share the premises of the chain of constructor `let`s. -/

variable
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    {frame : List CertiLean.Runtime.Value} {size : Nat} {token flag : FVarId}
    {inner : Code .impure} {lets : List (LetDecl .impure)}
    {masked owned masked' owned' : List FVarId} {indices indices' : List Nat}
    (chain : ResetLets directContext token flag lets masked indices owned masked' indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)

include includes checkedProgramInput directContext_eq functionNames setterHeader room chain literals

/--
**The constructor `let`s at the entry of a reset block's body, with their locals counted.** The
constructor `let`s `lets` of `ResetLets directContext token flag lets masked indices owned masked'
indices' owned'` extend a counted simulation of their continuation `inner` at `ResetReuseEntry` of
`owned'`, `masked'` and `indices'` where the local of every `let` of `lets` is counted
(`State.CountedAt`) to one of `lets` followed by `inner` at `ResetReuseEntry` of `owned`, `masked`
and `indices`, at the same headroom, result relation, execution continuation, lexical root `root`
and Clight tail `clightTail`, for every frame, size of the reuse cell and runtime that includes the
constructor layer, when the count `1` of each new object has room for increments by `headroom`
(`room`) and the literal premises hold if a `let` binds a literal (`literals`): the case of no
open cell and no counted local before the `let`s of
`LocatedEntryRelation.countedResetLetsCellsRecursive` at the owned locals `masked ++ owned`; it is `LocatedEntryRelation.countedResetLetsCountedRecursiveWith` at
the further entry premise `True`.
-/
theorem LocatedEntryRelation.countedResetLetsCountedRecursive
    (innerRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (fun state => ResetReuseEntry directContext frame owned' masked' indices' size token flag
          state ∧ ∀ id ∈ lets.map (·.fvarId), state.CountedAt id) inner root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (ResetReuseEntry directContext frame owned masked indices size token flag)
      (lets.foldr (fun declaration code => .let declaration code) inner) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (LocatedEntryRelation.countedResetLetsCountedRecursiveWith includes checkedProgramInput
      directContext_eq functionNames setterHeader room (extra := fun _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ => trivial) chain literals (by intros; trivial)
      (LocatedRecursiveWith.withTrue_iff.mpr innerRecursive))

/--
**The constructor `let`s at the entry of a reset block's body.** The constructor `let`s `lets` of
`ResetLets directContext token flag lets masked indices owned masked' indices' owned'` extend a
counted simulation of their continuation `inner` at `ResetReuseEntry` of `owned'`, `masked'` and
`indices'` to one of `lets` followed by `inner` at `ResetReuseEntry` of `owned`, `masked` and
`indices`, at the same headroom, result relation, execution continuation, lexical root `root` and
Clight tail `clightTail`, for every frame, size of the reuse cell and runtime that includes the
constructor layer, when the count `1` of each new object has room for increments by `headroom`
(`room`) and the literal premises hold if a `let` binds a literal (`literals`): the case of no
open cell of `LocatedEntryRelation.countedResetLetsCellsRecursive` at the owned locals
`masked ++ owned`; it is
`LocatedEntryRelation.countedResetLetsCountedRecursive` with the counts of the locals dropped.
-/
theorem LocatedEntryRelation.countedResetLetsRecursive
    (innerRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntry directContext frame owned' masked' indices' size token flag) inner root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (ResetReuseEntry directContext frame owned masked indices size token flag)
      (lets.foldr (fun declaration code => .let declaration code) inner) root clightTail :=
  LocatedEntryRelation.countedResetLetsCountedRecursive includes checkedProgramInput
    directContext_eq functionNames setterHeader room chain literals
    (CountedLocatedRecursiveWith.of_and innerRecursive)

end Counted

end ResetLets

/-- A constructor `let` with a runtime field changes no read of a local and no object at an open
reuse cell of `ResetCellsFact`, and its value is the next address, for every frame, list of owned
locals, list of cells, pending values, declaration and evaluation: it allocates at the next
address, which is no cell (`State.CellsOwnedBy.next_not_mem`). -/
theorem ResetCellsFact.constructorAway {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ResetCellsFact frame owned cells pending state)
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    (∀ id, evaluatedState.read id = state.read id) ∧
      (∀ cell ∈ cells, evaluatedState.heap cell = state.heap cell) ∧
        value = .heap state.next := by
  rw [valueShape] at evaluation
  obtain ⟨values, -, rfl, value_eq⟩ := EvalLet.referenceConstructor_eq reference evaluation
  have nextOut : state.next ∉ cells := holds.owners.next_not_mem holds.below
  exact ⟨fun id => state.read_allocateConstructor info values id, fun cell member =>
    CertiLean.Runtime.State.allocate_preserves_lookup state _ cell fun same =>
      nextOut (same ▸ member), value_eq⟩

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The reuse block at open enclosing reuse cells, keeping a fact of the enclosing blocks, with a
carried premise.** `countedHeldReuseJoinKeptRecursive` at the entry premises `CountsReady
headroom`, its fact and `extra`, when the body of `reusejp` has a simulation at its fact and
`extra` (`reuseBodyRecursive`) and `extra` survives the steps of the reuse switch and its jumps as
in `countedReuseJoinTailRecursiveWith` (`extraPreserve`, `extraSetTag`, `extraObjectSet`,
`extraConstructor`, `extraStore`, `extraJump`). It is `countedReuseJoinTailRecursiveWith` at the
facts of `countedHeldReuseJoinKeptRecursive`.
-/
theorem LocatedEntryRelation.countedHeldReuseJoinKeptRecursiveWith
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat} {cells : List CertiLean.Runtime.Address}
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds directContext lowered
        functionContinuation root)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ rsw.alloc.fvarId.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (keepScalar :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {wordIndex offset : Nat} {type : Expr}, keep source →
        CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
          source later → keep later)
    (keepUSize :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {index : Nat}, keep source →
        CertiLean.Runtime.USizeSet object index value source later → keep later)
    {bodyKeep : CertiLean.Runtime.State → Prop}
    (keepBind : ∀ {state : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address},
      keep state →
        (∀ object, state.heap address = some object → object.header.references ≠ .uncounted) →
          bodyKeep (state.write z.fvarId (.heap address)))
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (extraPreserve : KeepsPreserveTarget extra)
    (extraSetTag :
      ∀ {tag : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.SetTag (.heap address) tag source later →
          runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
              (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
              (.int (UInt32.ofNat tag)) laterMemory →
          extra allocation later laterMemory)
    (extraObjectSet :
      ∀ {index : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃value : SourceValue⦄
        ⦃targetValue : Value⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites projectionIds.objectPointerType memory
              (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
              targetValue laterMemory →
          extra allocation later laterMemory)
    (extraConstructor :
      ∀ {allocation laterAllocation : BlockAllocation} {targetMemory laterMemory : Memory.State}
        {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {value : Runtime.Value},
        sourceState.allocateConstructor rsw.info values = (evaluatedState, value) →
          allocation.Extends laterAllocation →
          (∀ address found, sourceState.heap address = some found →
            address < allocation.sourceNext ∧
              targetMemory.PreservesReservedBlocks
                (fun block => block = allocation.embedding address) laterMemory) →
          (∃ reserved, AllocationStateRelation projectionIds reserved allocation sourceState
            targetMemory) →
          (rsw.info.usize = 0 → rsw.info.ssize < 8 →
            EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
                targetMemory →
              EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
                ((Runtime.model primitives).write evaluatedState rsw.alloc.fvarId value).heap
                laterMemory) →
          extra allocation sourceState targetMemory →
            extra laterAllocation
              ((Runtime.model primitives).write evaluatedState rsw.alloc.fvarId value)
              laterMemory)
    (extraStore : KeepsScalarStoreExtend extra)
    (extraJump : KeepsJump extra)
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives projectionIds directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ =>
                    ResetCellsFact frame (z.fvarId :: restOwned) cells [] sourceState ∧
                      bodyKeep sourceState,
                  extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩))) clightTail root
      (entryPremises :=
        [CountsReady headroom,
          fun _ source _ => ResetReuseEntryHeldCells directContext frame held masked indices size
            token flag cells source ∧ keep source,
          extra]) := by
  obtain ⟨_, _, _, _, allocArgs, -, -, -, -, allocValue, argsEq, -⟩ :=
    Source.Ownership.reuseSwitchOf?_eq_some reuseSwitch
  -- The reuse cell of a fast arm is no open cell: the frame owns the open cells.
  have cellAway : ∀ {cell : CertiLean.Runtime.Address} {code : Code .impure}
      {state : CertiLean.Runtime.State},
      ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token cell cells
        code state → cell ∉ cells := by
    intro cell code state fast member
    obtain ⟨_, _, _, _, _, _, _, tokenRead, -, -, cellFact, -⟩ := id fast
    exact cellFact.away_frame List.mem_cons_self (named cell member) (.heap cell)
      (List.mem_append_right _
        (List.mem_filterMap.mpr ⟨token, List.mem_cons_self, tokenRead⟩)) rfl
  have keepAt : ∀ {state : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
      {object : CertiLean.Runtime.HeapObject}, keep state → address ∉ cells →
        keep (state.replaceObject address object) := fun kept away =>
    keepHeap kept (fun _ => rfl) fun _ member =>
      CertiLean.Runtime.Heap.insert_other _ _ _ _ fun same => away (same ▸ member)
  have bindKeep : ∀ {args : Array (Arg .impure)} {y : FVarId}
      {state boundState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
      {address : CertiLean.Runtime.Address},
      args.toList = [.fvar y] → EvalArgs (Runtime.model primitives) state args.toList values →
        CertiLean.bindParams (Runtime.model primitives) [z] values state = some boundState →
          keep state → state.read y = some (.heap address) →
            (∀ object, state.heap address = some object →
              object.header.references ≠ .uncounted) → bodyKeep boundState := by
    intro args y state boundState values address shape evaluated bound kept heap counted
    rw [shape] at evaluated
    obtain ⟨value, rfl, read⟩ := evalArgs_single evaluated
    obtain rfl : state.write z.fvarId value = boundState := Option.some.inj bound
    obtain rfl : value = .heap address := Option.some.inj (read.symm.trans heap)
    exact keepBind kept counted
  exact LocatedEntryRelation.countedReuseJoinTailRecursiveWith
    (fact := fun source =>
      ResetReuseEntryHeldCells directContext frame held masked indices size token flag cells
        source ∧ keep source)
    (bodyFact := fun source => ResetCellsFact frame (z.fvarId :: restOwned) cells [] source ∧
      bodyKeep source)
    (armFact := fun code state => (∃ cell, reuseArmFact
      (ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token cell cells)
      (fun _ state =>
        ResetCellsFact frame held cells [] state ∧ ObjectLocalsBoxed directContext held state)
      code state) ∧ keep state)
    (allocatedFact := fun source =>
      ResetCellsFact frame (rsw.alloc.fvarId :: restOwned) cells [] source ∧ keep source ∧
        (∃ address, source.read rsw.alloc.fvarId = some (.heap address)) ∧
          source.CountedAt rsw.alloc.fvarId)
    constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader
    setters littleEndian compatibility header structural reuseSwitch reuseTarget flagType
    reference room
    (fun {source byte code} holds read chosen => ⟨by
      rcases holds.1 with ⟨cell, fields, flagRead, cellFact, tokenRead,
          ⟨object, usizeFields, scalarBytes, lookup, payload⟩, maskedReads, nonScalar,
          length⟩ |
        ⟨flagRead, covered, boxed⟩
      · cases flagRead.symm.trans read
        have keptReads :
            (pairs.map Prod.fst).map source.read =
              (pairs.map Prod.snd).map (fun index => fields[index]?) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun pair member =>
            map_eq_of_mem_zip maskedReads pair (keptPairs pair member)
        have present :
            ∀ value ∈ ([] : List CertiLean.Runtime.Value) ++
                (pairs.map Prod.fst).filterMap source.read,
              CertiLean.Source.Ownership.Invariant.PresentValue source value := by
          intro value member
          rw [List.nil_append] at member
          obtain ⟨id, idMember, readId⟩ := List.mem_filterMap.mp member
          obtain ⟨⟨first, second⟩, pairMember, rfl⟩ := List.mem_map.mp idMember
          have inZip := keptPairs _ pairMember
          have field : source.read first = fields[second]? :=
            map_eq_of_mem_zip maskedReads _ inZip
          have heldMember : first ∈ held :=
            fastReorder.subset (List.mem_append_right _ (List.mem_append_left _
              (List.mem_map.mpr ⟨_, pairMember, rfl⟩)))
          cases value with
          | tagged _ => trivial
          | heap address =>
              exact cellFact.live address (List.mem_append_left _
                (List.mem_filterMap.mpr ⟨first, List.mem_cons_of_mem _ heldMember, readId⟩))
          | scalar scalar =>
              rw [readId] at field
              exact (nonScalar _ (List.mem_of_getElem? field.symm) scalar rfl).elim
        exact ⟨cell, reuseArmFact_select reuseSwitch
          (fun _ rest parsed => ⟨reuseFuel, rsw.stores, rsw.target, [], fields, [], parsed,
            tokenRead, ⟨object, usizeFields, scalarBytes, lookup, payload⟩,
            FieldPositions.of_reads keptReads (by rw [length]; exact storedPositions),
            cellFact.perm ((fastReorder.symm.cons token).filterMap _), present⟩)
          (fun one => absurd one (by decide)) chosen⟩
      · cases flagRead.symm.trans read
        exact ⟨0, reuseArmFact_select reuseSwitch (fun zero => absurd zero (by decide))
          (fun _ rest => ⟨covered, boxed⟩) chosen⟩, holds.2⟩)
    (fun {tag code source later value} ⟨⟨cell, holds⟩, kept⟩ read set => by
      have fast : ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token
          cell cells code source := holds
      refine ⟨⟨cell, reuseArmFact_setTag holds read set⟩, ?_⟩
      obtain ⟨_, _, _, _, _, _, _, tokenRead, -⟩ := id fast
      rw [tokenRead] at read
      cases read
      cases set
      exact keepAt kept (cellAway fast))
    (fun {tag code source} ⟨⟨cell, holds⟩, _⟩ => by
      have fast : ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token
          cell cells code source := holds
      exact fast.countedAt)
    (fun {index valueId next source later object value} ⟨⟨cell, holds⟩, kept⟩ read valueRead
        store => by
      have fast : ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token
          cell cells (.oset token index (.fvar valueId) next) source := holds
      have away := cellAway fast
      obtain ⟨_, _, _, _, _, pending, parsed, tokenRead, -, -, cellFact, -⟩ := fast
      obtain ⟨rest, -, rfl⟩ := storedFields_oset parsed
      have cellFact : ResetCellsFact frame
          (token :: valueId :: (reuseStoredLocals rest ++ (pairs.map Prod.fst ++ restOwned)))
          (cell :: cells) pending source := cellFact
      refine ⟨⟨cell, reuseArmFact_objectSet holds read valueRead
        (fun other member => cellFact.away_frame (List.mem_cons_of_mem _ member)
          (named other member) value (List.mem_append_right _ (List.mem_filterMap.mpr
            ⟨valueId, List.mem_cons_of_mem _ List.mem_cons_self, valueRead⟩)))
        store⟩, ?_⟩
      rw [tokenRead] at read
      cases read
      cases store
      exact keepAt kept away)
    (fun {index next source later object} ⟨⟨cell, holds⟩, kept⟩ read store => by
      have fast : ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token
          cell cells (.oset token index .erased next) source := holds
      refine ⟨⟨cell, reuseArmFact_objectSetErased holds read store⟩, ?_⟩
      obtain ⟨_, _, _, _, _, _, _, tokenRead, -⟩ := id fast
      rw [tokenRead] at read
      cases read
      cases store
      exact keepAt kept (cellAway fast))
    (fun {index value next source} ⟨⟨cell, holds⟩, _⟩ => by
      have fast : ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token
          cell cells (.oset token index value next) source := holds
      exact fast.countedAt)
    (fun {code state evaluatedState value} ⟨⟨_, covered, boxed⟩, kept⟩ evaluation => by
      obtain ⟨reads, heaps, valueEq⟩ := covered.constructorAway allocValue reference evaluation
      refine ⟨ResetCellsFact.constructorLet allocValue (argsEq.symm.trans consumedArgs) reference
        consumedTypes slowReorder allocFresh covered
        (fun other member => List.mem_append_right _ (named other member)) boxed evaluation,
        keepWrite (keepHeap kept reads heaps) fun other member => guardedFresh other member,
        ⟨state.next, ?_⟩, (LocalCount.constructorLet allocValue reference evaluation).countedAt⟩
      rw [valueEq]
      exact (CertiLean.Runtime.State.read_write _ _ _ _).trans (ite_eq_left rfl))
    (fun holds step => ⟨holds.1.scalarSet step, keepScalar holds.2.1 step,
      by cases step <;> exact holds.2.2.1,
      holds.2.2.2.keep (CertiLean.Runtime.ScalarSet.keepsCounted step)⟩)
    (fun holds step => ⟨holds.1.usizeSet step, keepUSize holds.2.1 step,
      by cases step <;> exact holds.2.2.1,
      holds.2.2.2.keep (CertiLean.Runtime.USizeSet.keepsCounted step)⟩) fits
    extraPreserve @extraSetTag @extraObjectSet extraConstructor extraStore extraJump
    (fun {args} shape {state boundState values} holds evaluated bound => by
      obtain ⟨⟨cell, holds⟩, kept⟩ := holds
      rw [reuseParams] at bound
      have fast : ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token
          cell cells (.jmp rsw.target _) state := holds
      obtain ⟨_, _, _, _, _, _, _, tokenRead, -, -, cellFact, -⟩ := id fast
      have fresh : cell ∉ cells := fun member =>
        cellFact.away_frame List.mem_cons_self (named cell member) (.heap cell)
          (List.mem_append_right _
            (List.mem_filterMap.mpr ⟨token, List.mem_cons_self, tokenRead⟩)) rfl
      have owners :
          state.CellsOwnedBy cells ((token :: restOwned).filterMap state.read ++ frame) :=
        CertiLean.Runtime.State.CellsOwnedBy.of_exclusive fun other member => by
          obtain ⟨object, lookup, references⟩ :=
            cellFact.exclusive other (List.mem_cons_of_mem _ member)
          exact ⟨object, lookup, references, List.mem_append_right _ (named other member)⟩
      exact ⟨ResetCellsFact.bindMove (fast.toCellsFact fresh owners) shape zFresh evaluated bound,
        bindKeep shape evaluated bound kept tokenRead (fast.countedAt cell tokenRead)⟩)
    (fun {args} shape {state boundState values} holds evaluated bound => by
      rw [reuseParams] at bound
      obtain ⟨_, allocRead⟩ := holds.2.2.1
      exact ⟨ResetCellsFact.bindMove holds.1 shape zFresh evaluated bound,
        bindKeep shape evaluated bound holds.2.1 allocRead (holds.2.2.2 _ allocRead)⟩)
    (fun same => reuseBodyRecursive same)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The reuse block at open enclosing reuse cells, keeping a fact of the enclosing blocks.** Under
lexical entries anchored at `root` and before the Clight tail `clightTail`, the reuse block
`jp reusejp z := body; cases f ...` whose `cases f` is a switch that `reuseSwitchOf? reuseFuel
token` reads (`rsw`, whose arms jump to `reusejp`, `reuseTarget`) has a counted simulation from
`headroom` at `ResetReuseEntryHeldCells directContext frame held masked indices size token flag
cells` and a fact `keep`, for every frame, list of owned locals `held`, list of field locals
`masked`, list of indices, size, list `cells` of the open reuse cells of enclosing reset blocks,
fact `keep`, list of locals `guarded` and fact `bodyKeep`, when: a frame value names each cell of
`cells` (`named`); the premises of the reuse switch hold (`flagType`, `reference`, `room`, `fits`);
the slow reuse arm allocates from the locals `consumed` of `held`, of object type (`consumedArgs`,
`consumedTypes`), and keeps the others, `restOwned` (`slowReorder`, `allocFresh`); the fast reuse
arm stores the locals `reuseStoredLocals rsw.stores` and keeps the fields at the indices of `pairs`,
which pair locals of `masked` with their indices in `indices` (`keptPairs`), the indices of the
stores and of `pairs` are the positions of the `size` object fields (`storedPositions`), and the
same `restOwned` remain (`fastReorder`); `reusejp` has the one parameter `z`, whose name no local of
`restOwned` has (`reuseParams`, `zFresh`); no local of `guarded` has the name of the new local of
the slow reuse arm (`guardedFresh`); a write of a local whose name no local of `guarded` has keeps
`keep` (`keepWrite`), so does a step that keeps the reads of all locals and the objects at the open
cells (`keepHeap`), and so do the scalar and machine-word stores (`keepScalar`, `keepUSize`); the
write to `z` of a heap value whose object, if any, is counted gives `bodyKeep` from `keep`
(`keepBind`); and the body of `reusejp`
has a simulation at `ResetCellsFact frame (z :: restOwned) cells []` and `bodyKeep` from
`headroom` under the join environment that contains `reuseJoin`, for every continuation with the
call continuation of `executionContinuation` and every emitted lowering of the body
(`reuseBodyRecursive`).

It is `countedReuseJoinTailRecursive`: the fast reuse arm at `ReuseCellsFact` at `cells`, entered by
`reuseArmFact_select`, whose stored values name no open cell, since the frame names each one and
every open cell has the count 1 (`ResetCellsFact.away_frame`), and ended by
`ReuseCellsFact.toCellsFact`, as the reuse cell is not an open cell and the frame owns the open
cells (`State.CellsOwnedBy.of_exclusive`), and by `ResetCellsFact.bindMove`; the slow reuse arm at
`ResetCellsFact` at `cells` (`ResetCellsFact.constructorLet`, `ResetCellsFact.scalarSet`,
`ResetCellsFact.usizeSet`, then `ResetCellsFact.bindMove`). The steps keep `keep`: the tag and
object stores of the fast reuse arm change only the reuse cell, which is no open cell; the
constructor `let` of the slow reuse arm allocates at an address that is no open cell
(`ResetCellsFact.constructorAway`) and writes its new local, which reads the new object; and each
jump writes to `z` the token, which reads the reuse cell, or the new local, both counted objects
(`ReuseCellsFact.countedAt`, `LocalCount.constructorLet`, kept by the stores of the slow arm).
It is `countedHeldReuseJoinKeptRecursiveWith` at the premise `True`.
-/
theorem LocatedEntryRelation.countedHeldReuseJoinKeptRecursive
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat} {cells : List CertiLean.Runtime.Address}
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds directContext lowered
        functionContinuation root)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ rsw.alloc.fvarId.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (keepScalar :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {wordIndex offset : Nat} {type : Expr}, keep source →
        CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
          source later → keep later)
    (keepUSize :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {index : Nat}, keep source →
        CertiLean.Runtime.USizeSet object index value source later → keep later)
    {bodyKeep : CertiLean.Runtime.State → Prop}
    (keepBind : ∀ {state : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address},
      keep state →
        (∀ object, state.heap address = some object → object.header.references ≠ .uncounted) →
          bodyKeep (state.write z.fvarId (.heap address)))
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives projectionIds directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ =>
                    ResetCellsFact frame (z.fvarId :: restOwned) cells [] sourceState ∧
                      bodyKeep sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (fun source => ResetReuseEntryHeldCells directContext frame held masked indices size token
        flag cells source ∧ keep source)
      (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩))) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (LocatedEntryRelation.countedHeldReuseJoinKeptRecursiveWith constructorIncludes
      setterIncludes argumentsEnvironment objectSetHeader tagHeader setters littleEndian
      compatibility header structural reuseSwitch reuseTarget reuseParams
      flagType reference room fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
      storedPositions fastReorder zFresh named guardedFresh keepWrite keepHeap keepScalar
      keepUSize keepBind
      (extra := fun _ _ _ => True) (by unfold KeepsPreserveTarget; intros; trivial)
      (by intros; trivial) (by intros; trivial) (by intros; trivial)
      (by unfold KeepsScalarStoreExtend; intros; trivial) (fun _ _ _ _ held => held)
      fun {_} same {_ _ _ _} bodyLowering =>
        LocatedRecursiveWith.withTrue_iff.mpr (reuseBodyRecursive same bodyLowering))

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The reuse block at the entry fact with held locals, its parameter counted, with a carried
premise.** `countedHeldReuseJoinCountedRecursive` at the entry premises `CountsReady headroom`, its
fact and `extra`, when the body of `reusejp` has a simulation at its fact and `extra`
(`reuseBodyRecursive`) and `extra` survives the steps of the reuse switch and its jumps as in
`countedHeldReuseJoinKeptRecursiveWith` (`extraPreserve`, `extraSetTag`, `extraObjectSet`,
`extraConstructor`, `extraStore`, `extraJump`). It is `countedHeldReuseJoinKeptRecursiveWith` at
no open cell, the fact `True` and the body fact `State.CountedAt z`.
-/
theorem LocatedEntryRelation.countedHeldReuseJoinCountedRecursiveWith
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat}
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds directContext lowered
        functionContinuation root)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (extraPreserve : KeepsPreserveTarget extra)
    (extraSetTag :
      ∀ {tag : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.SetTag (.heap address) tag source later →
          runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
              (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
              (.int (UInt32.ofNat tag)) laterMemory →
          extra allocation later laterMemory)
    (extraObjectSet :
      ∀ {index : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃value : SourceValue⦄
        ⦃targetValue : Value⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites projectionIds.objectPointerType memory
              (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
              targetValue laterMemory →
          extra allocation later laterMemory)
    (extraConstructor :
      ∀ {allocation laterAllocation : BlockAllocation} {targetMemory laterMemory : Memory.State}
        {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {value : Runtime.Value},
        sourceState.allocateConstructor rsw.info values = (evaluatedState, value) →
          allocation.Extends laterAllocation →
          (∀ address found, sourceState.heap address = some found →
            address < allocation.sourceNext ∧
              targetMemory.PreservesReservedBlocks
                (fun block => block = allocation.embedding address) laterMemory) →
          (∃ reserved, AllocationStateRelation projectionIds reserved allocation sourceState
            targetMemory) →
          (rsw.info.usize = 0 → rsw.info.ssize < 8 →
            EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
                targetMemory →
              EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
                ((Runtime.model primitives).write evaluatedState rsw.alloc.fvarId value).heap
                laterMemory) →
          extra allocation sourceState targetMemory →
            extra laterAllocation
              ((Runtime.model primitives).write evaluatedState rsw.alloc.fvarId value)
              laterMemory)
    (extraStore : KeepsScalarStoreExtend extra)
    (extraJump : KeepsJump extra)
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives projectionIds directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => CoveredFact frame (z.fvarId :: restOwned) sourceState ∧
                    sourceState.CountedAt z.fvarId,
                  extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩))) clightTail root
      (entryPremises :=
        [CountsReady headroom,
          fun _ source _ => ResetReuseEntryHeld directContext frame held masked indices size
            token flag source,
          extra]) := by
  have kept := LocatedEntryRelation.countedHeldReuseJoinKeptRecursiveWith (cells := [])
    (keep := fun _ => True) (guarded := [])
    (bodyKeep := fun state => state.CountedAt z.fvarId) (typeName := typeName)
    (resultType := resultType) (clightTail := clightTail)
    constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
    littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams flagType
    reference room fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
    storedPositions fastReorder zFresh (fun _ member => absurd member List.not_mem_nil)
    (fun _ member => absurd member List.not_mem_nil)
    (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ counted => by
      intro address read object lookup
      rw [CertiLean.Runtime.State.read_write, if_pos rfl] at read
      cases read
      exact counted object lookup)
    extraPreserve @extraSetTag @extraObjectSet extraConstructor extraStore extraJump
    (fun same => by
      intro _ _ _ _ bodyLowering
      simp only [ResetCellsFact.nil_iff]
      exact reuseBodyRecursive same bodyLowering)
  intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHolds
  exact kept valid avoids below unreserved located counts ⟨holds, trivial⟩ extraHolds

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The reuse block at the entry fact with held locals, its parameter counted.** Under lexical entries
anchored at `root` and before the Clight tail `clightTail`, the reuse block `jp reusejp z := body;
cases f ...` whose `cases f` is a switch that `reuseSwitchOf? reuseFuel token` reads (`rsw`, whose
arms jump to `reusejp`, `reuseTarget`) has a counted simulation from `headroom` at
`ResetReuseEntryHeld directContext frame held masked indices size token flag`, for every frame, list
of owned locals `held`, list of field locals `masked`, list of indices and size, when: the premises
of the reuse switch hold (`flagType`, `reference`, `room`, `fits`); the slow reuse arm allocates
from the locals `consumed` of `held`, of object type (`consumedArgs`, `consumedTypes`), and keeps
the others, `restOwned` (`slowReorder`, `allocFresh`); the fast reuse arm stores the locals
`reuseStoredLocals rsw.stores` and keeps the fields at the indices of `pairs`, which pair locals of
`masked` with their indices in `indices` (`keptPairs`), the indices of the stores and of `pairs` are
the positions of the `size` object fields (`storedPositions`), and the same `restOwned` remain
(`fastReorder`); `reusejp` has the one parameter `z`, whose name no local of `restOwned` has
(`reuseParams`, `zFresh`); and the body of `reusejp` has a simulation at `CoveredFact frame (z ::
restOwned)` and `State.CountedAt z` from `headroom` under the join environment that contains
`reuseJoin`, for every continuation with the call continuation of `executionContinuation` and every
emitted lowering of the body (`reuseBodyRecursive`): both jumps bind `z` to a counted object, the
reuse cell or the new object. It is
`LocatedEntryRelation.countedHeldReuseJoinCountedRecursiveWith` at the further entry premise `True`.
-/
theorem LocatedEntryRelation.countedHeldReuseJoinCountedRecursive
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat}
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds directContext lowered
        functionContinuation root)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives projectionIds directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => CoveredFact frame (z.fvarId :: restOwned) sourceState ∧
                    sourceState.CountedAt z.fvarId])) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (ResetReuseEntryHeld directContext frame held masked indices size token flag)
      (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩))) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (LocatedEntryRelation.countedHeldReuseJoinCountedRecursiveWith (typeName := typeName)
      (resultType := resultType) (clightTail := clightTail)
      constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
      littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams
      flagType reference room fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
      storedPositions fastReorder zFresh
      (extra := fun _ _ _ => True) (by unfold KeepsPreserveTarget; intros; trivial)
      (by intros; trivial) (by intros; trivial) (by intros; trivial)
      (by unfold KeepsScalarStoreExtend; intros; trivial) (fun _ _ _ _ held => held)
      fun {_} same {_ _ _ _} bodyLowering =>
        LocatedRecursiveWith.withTrue_iff.mpr (reuseBodyRecursive same bodyLowering))

end CertiLean.CompCert.V318.Concrete.Runtime
