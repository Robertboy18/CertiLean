/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Jump.Premised
import CertiLeanTest.Body.ShapedJoin

/-!
# The `jmp` step of `joinLit` under entry premises

* `premises_keep`: the related scalar areas of the constructor objects (`ScalarHeapReady`) and the
  reference counts at every headroom (`CountsReady`) survive jumps (`KeepsJump`), from
  `ScalarHeapReady.keepsJump` and `CountsReady.keepsJump`;
* `premisedJump`: every jump of `joinLit`'s body to `_jp.3`, at the root `lexicalRoot` and every
  Clight tail, under the entry premises `[ScalarHeapReady, CountsReady headroom]`:
  `JumpStructuralEnvironment.premisedJumpRecursive` at `certifiedJumpEnvironment`,
  `programEnvironment`, `lp64BoxHeader` and `premises_keep`, with the framed join body
  `framedJoinBody` anchored at the root and weakened by the two premises
  (`LocatedRecursiveWith.append_entryPremises`);
* `premisedJoinPoint`: the declaration of `_jp.3` before such a jump, under the empty join
  environment and the same premises, root and tail (`LocatedRecursiveWith.joinPoint` at entry
  premises);
* `joinedScalarHeapCallRun`: the premise of `JoinedCallee.scalarHeapCallRun` holds for every
  callee whose body has a framed simulation at every root, entry locals and Clight tail (with no
  entry premise), weakened by `ScalarHeapReady` (`LocatedRecursiveWith.append_entryPremises`).
-/

namespace CertiLeanTest.Body.PremisedJump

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

/-- `ScalarHeapReady` and `CountsReady headroom` survive jumps. -/
theorem premises_keep (headroom : Nat) :
    ∀ premise ∈ [ScalarHeapReady, CountsReady headroom], KeepsJump premise := by
  intro premise member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ScalarHeapReady.keepsJump
  · exact CountsReady.keepsJump headroom

/-- Every jump of `joinLit`'s body to `_jp.3` under the entry premises `ScalarHeapReady` and
`CountsReady headroom`, at the root `lexicalRoot` and every Clight tail:
`premisedJumpRecursive` at `certifiedJumpEnvironment`, `programEnvironment`, `lp64BoxHeader` and
`premises_keep`, with the framed join body `framedJoinBody` anchored at the root under the two
premises. -/
theorem premisedJump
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
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    (headroom : Nat)
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, internalDeclaration.type⟩)
      (some fun _ => True) checked runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation
      (JoinEnv.empty.insert joinTarget) sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, internalDeclaration.type⟩)
        (ResultRelation checked runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation))
      (.jmp (uniqFVarId 7) arguments) clightTail (some lexicalRoot)
      (entryPremises := [ScalarHeapReady, CountsReady headroom]) := by
  obtain ⟨header⟩ := lp64BoxHeader
  exact
    (certifiedJumpEnvironment projectionIds functionContinuation).premisedJumpRecursive
      (programEnvironment runtime functionContinuation) header (premises_keep headroom)
      (fun {_} _ => jumpPreserves_true)
      fun {_} lookup {_} callContinuation_eq {_ _ _ _} bodyLowering => by
        obtain rfl := joinTarget_of_lookup lookup
        rw [bodyLowering.lowering.clightJoins_eq_nil joinTarget_emitJoinPoints,
          ← callContinuation_eq]
        exact
          LocatedRecursiveWith.append_entryPremises [ScalarHeapReady, CountsReady headroom]
            (FramedLocatedRecursiveOn.anchor
              (framedJoinBody primitives_call literalRefinement) _)

/-- The declaration of `_jp.3` before a jump to it, under the empty join environment, the entry
premises `ScalarHeapReady` and `CountsReady headroom`, the root `lexicalRoot` and every Clight
tail: `LocatedRecursiveWith.joinPoint` on `premisedJump`. -/
theorem premisedJoinPoint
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
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    (headroom : Nat)
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, internalDeclaration.type⟩)
      (some fun _ => True) checked runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation JoinEnv.empty
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, internalDeclaration.type⟩)
        (ResultRelation checked runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation))
      (.jp joinTarget (.jmp (uniqFVarId 7) arguments)) clightTail (some lexicalRoot)
      (entryPremises := [ScalarHeapReady, CountsReady headroom]) :=
  LocatedRecursiveWith.joinPoint (premisedJump headroom primitives_call literalRefinement)

/-- The internal call of every callee whose body declares join points and has a framed simulation
at every root, entry locals and Clight tail, under the entry premise `ScalarHeapReady`:
`JoinedCallee.scalarHeapCallRun` on the framed simulation weakened by the premise. -/
theorem joinedScalarHeapCallRun
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {invariant : CertiLean.Runtime.State → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (framed :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        (clightTail : List Clight.Statement),
        FramedLocatedRecursiveOn invariant program runtime primitives projectionIds
          callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
          rootMemory callee.declaration.type JoinEnv.empty (.returned result bodyState)
          callee.code clightTail (some ⟨callee.declaration.params.toList, callee.code⟩))
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryInvariant : invariant entryState)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ReadyCallRun program runtime projectionIds ScalarHeapReady callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  callee.scalarHeapCallRun
    (fun entryLocals rootAllocation reserved rootMemory clightTail =>
      (framed entryLocals rootAllocation reserved rootMemory clightTail).append_entryPremises
        [ScalarHeapReady])
    bound typed entryInvariant execution

end

end CertiLeanTest.Body.PremisedJump
