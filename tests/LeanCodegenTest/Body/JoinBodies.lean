/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Jump.Bodies
import LeanCodegenTest.Body.ShapedJoin

/-!
# The framed body of `joinLit` from the join-body invariant

`LeanCodegenTest.Body.ShapedJoin.framedJump` discharges the hypothesis `bodyRecursive` of
`framedJumpRecursiveOnAt` at the single source join environment `JoinEnv.empty.insert joinTarget`.
These tests derive the same framed body of `joinLit` from the invariant of `Jump/Bodies.lean`,
under every source join environment that extends the syntactic one:

* `joinTarget_declared`, `joinsExtend` and `not_extends_empty`: instances of `JoinEnv.Extends`,
  and the empty join environment does not extend the one that declares `_jp.3`;
* `joinBodies`: the join bodies `FramedJoinBodies` of `JoinEnv.empty.insert joinTarget`, from
  `FramedJoinBodies.empty` and `FramedJoinBodies.insert` at the join body `framedJoinBodyAt`;
* `underJump`: every jump to `_jp.3` under every extending join environment
  (`FramedLocatedRecursiveUnder.jump` at `joinBodies`);
* `underRecursive`: the whole body under every source join environment
  (`FramedLocatedRecursiveUnder.joinPoint_of_body`, `scalarIf` on `b`, `scalarLiteralLet` for
  `_x.8 := 3` and `jump`), whose arms use the join bodies that `joinPoint_of_body` provides;
* `framedRecursiveOfBodies`: the framed recursion of `ShapedJoin.framedRecursive` from
  `underRecursive` (`recursiveOnAt_of_empty`);
* the example: the exact body certificate of the generated function from `underRecursive`
  (`LocatedRoot.body_of_framedLocatedRecursiveOnAt` at `locatedRoot`, `JoinEnv.Extends.empty`).
-/

namespace LeanCodegenTest.Body.JoinBodies

open Lean
open Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd
open LeanCodegen.EndToEnd.JoinLit
open LeanCodegenTest.Body.ShapedJoin

noncomputable section

/-- The join environment of `joinLit` after its join declaration selects `joinTarget` at
`_jp.3`. -/
theorem joinTarget_declared :
    (JoinEnv.empty.insert joinTarget) (uniqFVarId 7) = some joinTarget := by
  have sameJoin : (uniqFVarId 7 == joinTarget.fvarId) = true := beq_self_eq_true (uniqFVarId 7)
  simp only [JoinEnv.insert, sameJoin, ite_true]

/-- Declaring `_jp.3` extends the empty join environment, which binds no join
(`JoinEnv.Extends.insert_of_fresh`). -/
theorem joinsExtend : JoinEnv.Extends (JoinEnv.empty.insert joinTarget) JoinEnv.empty :=
  JoinEnv.Extends.insert_of_fresh rfl

/-- The empty join environment does not extend the one that declares `_jp.3`. -/
theorem not_extends_empty : ¬ JoinEnv.Extends JoinEnv.empty (JoinEnv.empty.insert joinTarget) := by
  intro extension
  have selected := extension joinTarget_declared
  simp [JoinEnv.empty] at selected

/-- The join bodies of the join environment that declares `_jp.3`, on the trivial invariant:
`FramedJoinBodies.insert` from `FramedJoinBodies.empty`, `jumpPreserves_true` and the join body
`framedJoinBodyAt`, which holds under every source join environment. -/
theorem joinBodies
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation continuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {root : Option LexicalRoot}
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    FramedJoinBodies (fun _ => True) checked runtime primitives projectionIds directContext
      lowered functionContinuation continuation targetLocals rootAllocation reserved rootMemory
      internalDeclaration.type (JoinEnv.empty.insert joinTarget) root :=
  FramedJoinBodies.insert rfl FramedJoinBodies.empty jumpPreserves_true (by
    intro bodyContinuation _ surfaceBody bodyInitialState bodyFinalState clightBodies
      bodyLowering
    exact FramedLocatedRecursiveUnder.of_forall fun _ _ =>
      framedJoinBodyAt primitives_call literalRefinement)

/-- Every jump to `_jp.3`, under every source join environment that extends the one that
declares it: `FramedLocatedRecursiveUnder.jump` at `spineJumpEnvironment`, `programEnvironment`,
`lp64BoxHeader` and `joinBodies`. -/
theorem underJump
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    FramedLocatedRecursiveUnder (fun _ => True) checked runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory internalDeclaration.type (JoinEnv.empty.insert joinTarget)
      (.jmp (uniqFVarId 7) arguments) clightTail (some lexicalRoot) := by
  obtain ⟨header⟩ := lp64BoxHeader
  exact
    FramedLocatedRecursiveUnder.jump (programEnvironment runtime functionContinuation) header
      (spineJumpEnvironment projectionIds functionContinuation) joinTarget_declared
      (joinBodies primitives_call literalRefinement)

/-- **The framed body of `joinLit` under every source join environment**, at the root
`lexicalRoot` and every Clight tail: the join declaration (`joinPoint_of_body` at
`FramedJoinBodies.empty` and `framedJoinBodyAt`), then the `if` on `b` (`scalarIf`), whose arms
jump to `_jp.3` with `x` or bind `_x.8 := 3` (`scalarLiteralLet`) and jump with it (`jump`), from
the join bodies that `joinPoint_of_body` provides, at the continuation of the `if`
(`FramedJoinBodies.of_callContinuation_eq`). -/
theorem underRecursive
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {clightTail : List Clight.Statement}
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    FramedLocatedRecursiveUnder (fun _ => True) checked runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory internalDeclaration.type JoinEnv.empty code clightTail
      (some lexicalRoot) := by
  obtain ⟨header⟩ := lp64BoxHeader
  refine
    FramedLocatedRecursiveUnder.joinPoint_of_body rfl FramedJoinBodies.empty jumpPreserves_true
      ?_ ?_
  · intro bodyContinuation _ surfaceBody bodyInitialState bodyFinalState clightBodies
      bodyLowering
    exact FramedLocatedRecursiveUnder.of_forall fun _ _ =>
      framedJoinBodyAt primitives_call literalRefinement
  · intro bodies
    have armBodies :=
      FramedJoinBodies.of_callContinuation_eq
        (ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
          executionContinuation)
        bodies
    refine FramedLocatedRecursiveUnder.scalarIf compatibility b_localType rfl ?_ ?_
    · intro alternative member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> kernel_rfl
    · intro alternative member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact
          FramedLocatedRecursiveUnder.jump (programEnvironment runtime functionContinuation)
            header (spineJumpEnvironment projectionIds functionContinuation)
            joinTarget_declared armBodies
      · exact
          FramedLocatedRecursiveUnder.scalarLiteralLet (certified := programCertificate)
            (functionDeclaration := internalDeclaration) ⟨rfl⟩ literalRefinement rfl (.uint8 3)
            letPreserves_true
            (FramedLocatedRecursiveUnder.jump (programEnvironment runtime functionContinuation)
              header (spineJumpEnvironment projectionIds functionContinuation)
              joinTarget_declared armBodies)

/-- The framed recursion of `joinLit`'s body at the empty source join environment, the
statement of `ShapedJoin.framedRecursive`, from `underRecursive`
(`FramedLocatedRecursiveUnder.recursiveOnAt_of_empty`). -/
theorem framedRecursiveOfBodies
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    FramedLocatedRecursiveOn (fun _ => True) checked runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory internalDeclaration.type JoinEnv.empty sourceResult code clightTail
      (some lexicalRoot) :=
  (underRecursive primitives_call literalRefinement).recursiveOnAt_of_empty JoinEnv.empty
    sourceResult

/-- The exact body certificate of `joinLit`'s generated function at the framed result relation,
at the primitives `JoinLit.primitives`, from the join-body invariant (`underRecursive` and
`LocatedRoot.body_of_framedLocatedRecursiveOnAt` at `locatedRoot`). -/
example {runtime : Concrete.Runtime.Interface} (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime))
    {b : Bool} {x : UInt8} {initialMemory entryMemory : Memory.State}
    {entryLocals : ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps : ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function
        [.int b.toUInt8.toUInt32, .int x.toUInt32]
        initialMemory entryLocals entryTemps entryMemory)
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    (reservedValid : ∀ block, reserved block → rootMemory.validBlock block)
    (rootAvoids : rootAllocation.embedding.Avoids reserved)
    (rootBelow : rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat)
    (localsUnreserved :
      ∀ {identifier block type}, entryLocals identifier = some (block, type) →
        ¬ reserved block)
    (rootExtension : rootAllocation.Extends (BlockAllocation.entry entryMemory.nextBlock))
    (rootFrame : rootMemory.PreservesReservedBlocks reserved entryMemory)
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (boolByteEntryState b x) code sourceResult) :
    Nonempty
      (BodyCertificate
        (FramedResultRelation reserved rootMemory internalDeclaration.type
          (ResultRelation checked runtime primitives projectionIds
            continuation.callContinuation entryLocals rootAllocation))
        directContext LP64ClightContext.context
        (Clight1FunctionEntry checked runtime)
        lowered continuation entryLocals entryTemps entryMemory JoinEnv.empty
        (boolByteEntryState b x) code sourceResult (placement continuation)) := by
  obtain ⟨root⟩ := locatedRoot projectionIds continuation entry
  exact
    root.body_of_framedLocatedRecursiveOnAt
      (underRecursive rfl (fun _ _ _ _ literal => literal) (JoinEnv.Extends.empty _)
        sourceResult)
      reservedValid rootAvoids rootBelow localsUnreserved
      (entryState_typed b x) trivial rootExtension rootFrame sourceExecution

end

end LeanCodegenTest.Body.JoinBodies
