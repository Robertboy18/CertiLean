/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Jump.Check
import CertiLeanTest.Body.ShapedJoin

/-!
# The framed body of `joinLit` from the join-body invariant

`CertiLeanTest.Body.ShapedJoin.framedJump` discharges the hypothesis `bodyRecursive` of
`framedJumpRecursiveOnAt` at the single source join environment `JoinEnv.empty.insert joinTarget`.
These tests derive the same framed body of `joinLit` from the invariant of `Jump/Bodies.lean`,
under every source join environment that extends the syntactic one:

* `joinTarget_declared`, `joinsExtend` and `not_extends_empty`: instances of `JoinEnv.Extends`,
  and the empty join environment does not extend the one that declares `_jp.3`;
* `joinBodies`: the join bodies `FramedJoinBodies` of `JoinEnv.empty.insert joinTarget`, from
  `FramedJoinBodies.empty` and `FramedJoinBodies.insert` at the join body `framedJoinBodyAt`;
* `underJump`: every jump to `_jp.3` under every extending join environment
  (`FramedLocatedRecursiveUnder.jump` at `joinBodies`);
* `bodyReady`: the join-point certificate `JoinBodyReady` of the body (`jp`, `scalarIf` on `b`,
  `scalarLiteralLet` for `_x.8 := 3` and `jmp`), with the join body `joinTarget.value` as a leaf;
* `bodyChecked`: the Boolean check `JoinBodyReady.check` accepts the body, with the join body as
  its only leaf (`joinBodyLeaf`), by kernel evaluation, and the next example gives its
  certificate by `JoinBodyReady.check_sound`;
* `byteJoinChecked`: the check accepts a body with a join point and no leaf, `byteJoin`, and the
  next example gives its framed body by the general `JoinBodyReady.framedOn_of_check`;
* `underRecursive`: the whole body under every source join environment, from `bodyReady` by the
  general `JoinBodyReady.framedUnder`;
* `framedRecursiveOfBodies`: the framed recursion of `ShapedJoin.framedRecursive` from
  `underRecursive` (`recursiveOnAt_of_empty`);
* the example: the exact body certificate of the generated function from `underRecursive`
  (`LocatedRoot.body_of_framedLocatedRecursiveOnAt` at `locatedRoot`, `JoinEnv.Extends.empty`).
-/

namespace CertiLeanTest.Body.JoinBodies

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.EndToEnd.JoinLit
open CertiLeanTest.Body.ShapedJoin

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
    {primitives : CertiLean.Runtime.Primitives}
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
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    FramedJoinBodies (fun _ => True) checked runtime primitives projectionIds directContext
      lowered functionContinuation continuation targetLocals rootAllocation reserved rootMemory
      internalDeclaration.type (JoinEnv.empty.insert joinTarget) root :=
  FramedJoinBodies.insert rfl FramedJoinBodies.empty jumpPreserves_true (by
    intro bodyContinuation _ surfaceBody bodyInitialState bodyFinalState clightBodies
      bodyLowering
    exact FramedLocatedRecursiveUnder.of_forall fun _ _ =>
      framedJoinBodyAt primitives_call literalRefinement)

/-- Every jump to `_jp.3`, under every source join environment that extends the one that
declares it: `FramedLocatedRecursiveUnder.jump` at `certifiedJumpEnvironment`, `programEnvironment`,
`lp64BoxHeader` and `joinBodies`. -/
theorem underJump
    {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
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
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    FramedLocatedRecursiveUnder (fun _ => True) checked runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory internalDeclaration.type (JoinEnv.empty.insert joinTarget)
      (.jmp (uniqFVarId 7) arguments) clightTail (some lexicalRoot) := by
  obtain ⟨header⟩ := lp64BoxHeader
  exact
    FramedLocatedRecursiveUnder.jump (programEnvironment runtime functionContinuation) header
      (certifiedJumpEnvironment projectionIds functionContinuation) joinTarget_declared
      (joinBodies primitives_call literalRefinement)

/-- The join-point certificate of `joinLit`'s body (`JoinBodyReady`): the join declaration
`_jp.3`, whose body is the leaf `joinTarget.value`, then the `if` on `b` (`scalarIf`), whose arms
jump to `_jp.3` with `x` (`jmp`) or bind `_x.8 := 3` (`scalarLiteralLet`) and jump with it. -/
theorem bodyReady {primitives : CertiLean.Runtime.Primitives} :
    JoinBodyReady (fun _ => True) primitives directContext internalDeclaration.type
      (· = joinTarget.value) (fun _ => False) JoinEnv.empty code := by
  refine .jp rfl jumpPreserves_true (.leaf rfl) (.scalarIf b_localType rfl ?_ ?_)
  · intro alternative member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> kernel_rfl
  · intro alternative member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .jmp _ joinTarget_declared
    · exact .scalarLiteralLet rfl (.uint8 3) letPreserves_true (.jmp _ joinTarget_declared)

/-- The leaf check of the join body of `joinLit`: the bodies whose first `let` binds `_uniq.4`,
the literal `0` that heads `joinTarget.value`. -/
def joinBodyLeaf : Code .impure → Bool
  | .let declaration _ => declaration.fvarId == uniqFVarId 4
  | _ => false

/-- `JoinBodyReady.check` accepts the body of `joinLit` under no join declaration, with the join
body as its only leaf: the kernel evaluates the freshness of `_jp.3`, the type of `b`, the route
and join points of the arms, the literal `_x.8 := 3` and the lookups of both jumps. -/
theorem bodyChecked :
    JoinBodyReady.check directContext internalDeclaration.type joinBodyLeaf (fun _ => false) []
      code = true := by
  kernel_rfl

/-- The certificate of `joinLit`'s body from the Boolean check (`JoinBodyReady.check_sound` at
`bodyChecked`), with the leaves that `joinBodyLeaf` accepts. -/
example {primitives : CertiLean.Runtime.Primitives} :
    JoinBodyReady (fun _ => True) primitives directContext internalDeclaration.type
      (joinBodyLeaf · = true) (fun _ => False) JoinEnv.empty code :=
  JoinBodyReady.check_sound (fun _ accepted => accepted)
    (fun _ rejected => absurd rejected Bool.false_ne_true) [] code bodyChecked

/-- A body in the context of `joinLit` with no leaf: the join point `_jp.9` returns `x`, then the
`if` on `b` jumps to it or returns `b`. -/
abbrev byteJoin : Code .impure :=
  .jp (.mk (uniqFVarId 9) (.num `_jp 9) #[] uint8 (.return (uniqFVarId 2)))
    (.cases (.mk ``UInt8 uint8 (uniqFVarId 1) #[
      .ctorAlt (constructor ``Bool.false 0) (.jmp (uniqFVarId 9) #[]),
      .ctorAlt (constructor ``Bool.true 1) (.return (uniqFVarId 1))]))

/-- `JoinBodyReady.check` accepts `byteJoin` with no leaf, by kernel evaluation (the returns of
`x` and `b` at the result type, the type of `b`, the route and the lookup of `_jp.9`). -/
theorem byteJoinChecked :
    JoinBodyReady.check directContext internalDeclaration.type (fun _ => false) (fun _ => false)
      [] byteJoin = true := by
  kernel_rfl

/-- The framed body of `byteJoin` at the root `lexicalRoot`, every Clight tail, source join
environment and result, from `byteJoinChecked` by `JoinBodyReady.framedOn_of_check`, with no
leaf. -/
example
    {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    FramedLocatedRecursiveOn (fun _ => True) checked runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory internalDeclaration.type sourceJoins sourceResult byteJoin clightTail
      (some lexicalRoot) := by
  obtain ⟨header⟩ := lp64BoxHeader
  obtain ⟨literalHeader⟩ := lp64LiteralHeader
  exact JoinBodyReady.framedOn_of_check (programEnvironment runtime functionContinuation) header
    literalHeader (certifiedJumpEnvironment projectionIds functionContinuation) compatibility
    (certified := programCertificate) (functionDeclaration := internalDeclaration) ⟨rfl⟩
    literalRefinement (leaf := fun _ => False) (letStep := fun _ => False)
    (fun _ rejected => absurd rejected Bool.false_ne_true)
    (fun _ rejected => absurd rejected Bool.false_ne_true) (fun _ impossible => impossible.elim)
    (fun _ impossible => impossible.elim) byteJoinChecked _ _ _ _

/-- **The framed body of `joinLit` under every source join environment**, at the root
`lexicalRoot` and every Clight tail: `JoinBodyReady.framedUnder` at `bodyReady`, the jump
environment `certifiedJumpEnvironment` and the join body `framedJoinBodyAt` as its leaf, from the
empty join bodies. -/
theorem underRecursive
    {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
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
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    FramedLocatedRecursiveUnder (fun _ => True) checked runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory internalDeclaration.type JoinEnv.empty code clightTail
      (some lexicalRoot) := by
  obtain ⟨header⟩ := lp64BoxHeader
  obtain ⟨literalHeader⟩ := lp64LiteralHeader
  refine bodyReady.framedUnder (programEnvironment runtime functionContinuation) header
    literalHeader (certifiedJumpEnvironment projectionIds functionContinuation) compatibility
    (certified := programCertificate) (functionDeclaration := internalDeclaration) ⟨rfl⟩
    literalRefinement ?_ (fun _ impossible => impossible.elim) FramedJoinBodies.empty
  intro leafCode isBody _ _ _ _
  subst isBody
  exact framedJoinBodyAt primitives_call literalRefinement

/-- The framed recursion of `joinLit`'s body at the empty source join environment, the
statement of `ShapedJoin.framedRecursive`, from `underRecursive`
(`FramedLocatedRecursiveUnder.recursiveOnAt_of_empty`). -/
theorem framedRecursiveOfBodies
    {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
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
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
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

end CertiLeanTest.Body.JoinBodies
