/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Call.Callee
import CertiLean.Simulation.Concrete.EntryPremises
import CertiLean.Simulation.Concrete.Heap.Counted
import CertiLean.Simulation.Concrete.Jump.Framed
import CertiLean.Simulation.Concrete.Jump.Premised
import CertiLean.Simulation.Concrete.Jump.Recursive

/-!
# The `jp` and `jmp` steps of the counted recursion

A join declaration `jp j xs := body; next` emits nothing into the current basic block, and the
source semantics runs `next` with `j` added to the join environment (`Exec.joinPoint_iff`). A jump
`jmp j ys` assigns the parameters of `j` and enters its body.

* `CountedLocatedRecursiveWith.joinPoint`: a counted simulation of `next` under the join
  environment extended by the declaration is one of `.jp declaration next`, at the same reserved
  blocks, root memory, result relation, headroom, fact, lexical root and Clight tail. The located
  relation moves to `next` at the same world, source state and target memory
  (`LocatedEntryRelation.joinPoint`), so the entry premises `CountsReady headroom` and `fact` carry
  over unchanged, and the simulation runs exactly the steps of `next`:
  `LocatedRecursiveWith.joinPoint` (`Jump/Framed.lean`) at these entry premises and Clight tail.
* `CountedLocatedRecursiveWith.anchor`: a counted simulation from unanchored located entries is
  one from located entries anchored at any lexical root.
* `JumpStructuralEnvironment.countedJumpRecursive`: the counted `jmp` step, the counted form of
  `JumpStructuralEnvironment.framedJumpRecursiveOnAt`. Binding the join parameters keeps the
  source heap (`Runtime.State.heap_next_of_bindParams`) and the parameter assignments keep every
  valid block outside the local blocks, among them every block of a heap object (the relation to
  the source state avoids the local blocks), so `CountsReady headroom` holds at the entry of the
  join body (`CountsReady.of_agreesAt`); every binding of the values of the jump arguments from a
  state with `fact` gives the fact `bodyFact` of the body (`entry`). A counted simulation of every
  selected join body at `bodyFact`, followed by the lowered join points of its emitted lowering,
  then gives one of the jump.

They hold for every program, join declaration, jump and continuation. The fact of the join body
may read the values of the jump arguments: `entry` receives their evaluation in the source state
(`EvalArgs`), which `jumpStep` passes on.
-/
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- **The counted `jp` step.** A join declaration extends a counted simulation of its
continuation `next`, under the join environment that contains `declaration`, to the declaration,
at the same reserved blocks, root memory, result relation, headroom `headroom`, fact `fact`,
lexical root `root` and Clight tail `clightTail`:
the source state, target state and memory are those of `next` (`LocatedEntryRelation.joinPoint`,
`Exec.joinPoint_iff`), so `CountsReady headroom` and `fact` hold there, and the simulation runs
exactly the steps of `next`: `LocatedRecursiveWith.joinPoint` at the entry premises of
`CountedLocatedRecursiveWith`. -/
theorem CountedLocatedRecursiveWith.joinPoint {program : CheckedProgram}
    {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat} {fact : Runtime.State → Prop}
    {declaration : FunDecl .impure} {next : Code .impure} {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        (sourceJoins.insert declaration) sourceResult resultRelation headroom fact next root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.jp declaration next) root
      clightTail :=
  LocatedRecursiveWith.joinPoint nextRecursive

/-- A counted simulation of `code` from unanchored located entries is one from located entries
anchored at any root `root`, under the same continuations, result relation, headroom, fact and
Clight tail (`LocatedEntryRelation.unanchored`). -/
theorem CountedLocatedRecursiveWith.anchor {program : CheckedProgram}
    {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat} {fact : Runtime.State → Prop} {code : Code .impure}
    {clightTail : List Clight.Statement}
    (recursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom fact code none clightTail)
    (root : Option LexicalRoot) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation code clightTail root
      (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located
  exact recursive reservedValid rootAvoids rootBelow localsUnreserved located.unanchored

namespace JumpStructuralEnvironment

/--
`countedJumpRecursive` with one further entry premise `extra`: the `jmp` step moves a located entry
at `.jmp fvarId arguments` to one at the body of the selected join point, where `CountsReady
headroom`, `bodyFact` and `extra` hold, when `extra` survives a step that keeps the source heap and
the blocks of its objects (`KeepsJump`, `extraJump`; `ScalarHeapReady.keepsJump`): the binding of
the parameters keeps the source heap, the world extends the entry world, and the assignments keep
every block of a heap object. The other premises are those of `countedJumpRecursive`.
-/
theorem countedJumpRecursiveWith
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {fact bodyFact : Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    (entry :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
            fact state →
            EvalArgs (Runtime.model primitives) state arguments.toList values →
            bindParams (Runtime.model primitives) declaration.params.toList values state =
              some boundState →
            bodyFact boundState)
    (extraJump : KeepsJump extra)
    (bodyRecursive :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          ∀ {bodyContinuation :
              ClightSemantics.Continuation (clightModel program runtime)},
            bodyContinuation.callContinuation =
                executionContinuation.callContinuation →
              ∀ {surfaceBody : Surface.Statement}
                {bodyInitialState bodyFinalState : ToClight.State}
                {clightBodies : List Clight.Statement}
                (bodyLowering :
                  SingletonEmittedCodeLowering directContext
                    LP64ClightContext.context declaration.value surfaceBody
                    bodyInitialState bodyFinalState clightBodies),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
                  primitives projectionIds directContext lowered functionContinuation
                  bodyContinuation targetLocals rootAllocation sourceJoins sourceResult
                  resultRelation declaration.value bodyLowering.lowering.clightJoins root
                  (entryPremises :=
                    [CountsReady headroom, fun _ sourceState _ => bodyFact sourceState,
                      extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.jmp fvarId arguments) clightTail
      root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  refine structural.jumpStep argumentsEnvironment header located sourceTyped sourceExecution
    fun {_} {_} {_} sourceJoin argumentsEvaluated binding {_} callContinuation_eq {_} {_} {_} {_}
      bodyLowering {_} {_} {_} bodyLocated bodyTyped allocationExtension reservedPreservation
      bodyExecution => ?_
  have relation := located.entry.invariant.state.runtime
  have preserved :=
    reservedPreservation
      (reserved := fun block =>
        ∃ address object, sourceState.heap address = some object ∧
          allocation.embedding address = block)
      (earlier := targetMemory)
      (fun _ ⟨_, _, lookup, equal⟩ => equal ▸ relation.heapBlockValid lookup)
      (fun {identifier _ type} lookupLocal ⟨_, _, lookup, equal⟩ => by
        subst equal
        exact relation.heapBlock_not_reserved lookup ⟨identifier, type, lookupLocal⟩)
      (Memory.State.PreservesReservedBlocks.refl _ targetMemory)
  have moved :=
    counts.of_agreesAt relation allocationExtension fun address object lookup =>
      preserved.agrees _ ⟨address, object, lookup, rfl⟩
  have heapEq := (Runtime.State.heap_next_of_bindParams binding).1
  have extraMoved :=
    extraJump relation heapEq allocationExtension
      (fun address object lookup => preserved.agrees _ ⟨address, object, lookup, rfl⟩) extraHolds
  exact
    bodyRecursive sourceJoin callContinuation_eq bodyLowering reservedValid rootAvoids rootBelow
      localsUnreserved bodyLocated
      (fun address object lookup => moved address object (heapEq ▸ lookup))
      (entry sourceJoin holds argumentsEvaluated binding) extraMoved bodyTyped
      (BlockAllocation.Extends.trans rootExtension allocationExtension)
      (reservedPreservation reservedValid localsUnreserved rootFrame) bodyExecution

/--
**The counted `jmp` step**, the counted form of `framedJumpRecursiveOnAt`, under lexical entries
anchored at `root`. The exact complete-program jump arguments and the structural setup of the
selected join `declaration` move a located entry at `.jmp fvarId arguments` to a located entry at
`declaration.value` after the parameter assignments (`jumpStep`). There `CountsReady headroom`
holds: the binding keeps the source heap (`Runtime.State.heap_next_of_bindParams`), the world
extends the entry world, and the assignments keep every valid block disjoint from the local
blocks, in particular the block of every heap object, whose count word and writable `m_rc` field
stay (`CountsReady.of_agreesAt`). The binding of the values of the arguments gives `bodyFact`
from `fact` (`entry`), and the memory keeps the `reserved` blocks of `rootMemory`. A counted
simulation of every selected join body at `bodyFact`, under every continuation with the call
continuation of `executionContinuation`, followed by the lowered join points of every emitted
lowering of the body, then gives one of the jump at `fact`.
-/
theorem countedJumpRecursive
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {fact bodyFact : Runtime.State → Prop}
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    (entry :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
            fact state →
            EvalArgs (Runtime.model primitives) state arguments.toList values →
            bindParams (Runtime.model primitives) declaration.params.toList values state =
              some boundState →
            bodyFact boundState)
    (bodyRecursive :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          ∀ {bodyContinuation :
              ClightSemantics.Continuation (clightModel program runtime)},
            bodyContinuation.callContinuation =
                executionContinuation.callContinuation →
              ∀ {surfaceBody : Surface.Statement}
                {bodyInitialState bodyFinalState : ToClight.State}
                {clightBodies : List Clight.Statement}
                (bodyLowering :
                  SingletonEmittedCodeLowering directContext
                    LP64ClightContext.context declaration.value surfaceBody
                    bodyInitialState bodyFinalState clightBodies),
                LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
                  primitives projectionIds directContext lowered functionContinuation
                  bodyContinuation targetLocals rootAllocation sourceJoins sourceResult
                  resultRelation declaration.value bodyLowering.lowering.clightJoins root
                  (entryPremises :=
                    [CountsReady headroom, fun _ sourceState _ => bodyFact sourceState])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.jmp fvarId arguments) clightTail
      root (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState]) :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedJumpRecursiveWith (extra := fun _ _ _ => True) argumentsEnvironment header structural
      entry (fun _ _ _ _ held => held)
      fun {_} sourceJoin {_} callContinuation_eq {_ _ _ _} bodyLowering =>
        LocatedRecursiveWith.withTrue_iff.mpr
          (bodyRecursive sourceJoin callContinuation_eq bodyLowering))

end JumpStructuralEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime
