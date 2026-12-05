/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.JoinLit.Execution
import LeanCodegen.Simulation.Concrete.Call.Framed
import LeanCodegen.Simulation.Concrete.Jump.Framed
import LeanCodegen.Simulation.Concrete.Jump.Spine

/-!
# The framed body of `joinLit`, through its join point and jumps

`joinLit` (`EndToEnd.JoinLit`) declares the join point `_jp.3` and jumps to it from both arms of
a `cases` on `b`. These tests compose the framed recursion of its body at lexical entries
anchored at `lexicalRoot` and every Clight tail (`FramedLocatedRecursiveOn`) on the trivial
invariant, from the framed steps of `Call/Framed.lean` and `Jump/Framed.lean` at the instances
of `joinLit`:

* `framedJoinBody`: the join body at the empty tail and no root, from
  `LocatedRecursiveWith.scalarLet`, `LocatedRecursiveWith.externCallLet` at `decEqCall`,
  `LocatedRecursiveWith.scalarTwoConstructor` and `LocatedRecursiveWith.returnLocal`;
* `framedJoinBodyAt`: the join body at every Clight tail and root, from
  `LocatedRecursiveWith.scalarLet`, `LocatedRecursiveWith.externCallLet` at
  `decEqCall`, `LocatedRecursiveWith.scalarTwoConstructor` and
  `LocatedRecursiveWith.returnLocal`;
* `spineJoinOrigins`: the emitted origins of the spine joins of `joinLit` at `lexicalRoot`
  (`EmittedFunctionSpineJoinOrigins.ofSingleJoin`): its only join `_jp.3` heads the body, with
  the origins `captureOrigins` of the parameters and of the join parameter;
* `certifiedSpineJoinOrigins`: the same origins derived from the function section certificate
  (`EmittedFunctionSpineJoinOrigins.ofCertifiedSingleJoin`), under the per-program checks that
  the entry is not boxed and the parameters are not void (`decide`);
* `joinsOnSpine`, `spineJoinsDeclaredOnSpine`: every join of the body lies on its emission spine
  (`CodeJoinsOnSpine`, by `CodeJoinsOnSpine.check_sound` and `decide`), so every join declared
  along the lexical spine at `lexicalRoot` is declared on the emission spine
  (`LexicalSpine.declaredJoinOnSpine_of_joinsOnSpine`); `joinsOnSpine_check_nested`: the check
  rejects a join inside a `cases` alternative;
* `joinsOnSpineOrigins`: the same origins from the general
  `EmittedFunctionSpineJoinOrigins.ofCertifiedJoinsOnSpine` at `joinsOnSpine`;
* `spineJumpEnvironment`: the structural jump environment of `joinLit` at `lexicalRoot`, from the
  general `JumpStructuralEnvironment.ofSpineJoinOrigins` at
  `functionSectionCertificate`, `sectionMember` and `joinsOnSpineOrigins`;
* `framedJump`: every jump to `_jp.3`, from
  `JumpStructuralEnvironment.framedJumpRecursiveOnAt` at the structural jump
  environment `spineJumpEnvironment`, the complete-program environment `programEnvironment`,
  the LP64 `lean_box` header `lp64BoxHeader` and `jumpPreserves_true`;
* `framedRecursive`: the whole body, from `FramedLocatedRecursiveOn.joinPoint`,
  `LocatedRecursiveWith.scalarTwoConstructor` on `b` and
  `LocatedRecursiveWith.scalarLet` for `_x.8 := 3`;
* `framedBodyCertificate`: the exact body certificate of the generated function at the framed
  result relation (`body_of_framedLocatedRecursiveOnAt` at `locatedRoot`), so every return
  of the function preserves the `reserved` blocks of `rootMemory` and returns a value of the
  generated type of `joinLit`'s result type. The example instantiates it at the primitives
  `JoinLit.primitives`.
-/

namespace LeanCodegenTest.Body.ShapedJoin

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

noncomputable section

/-- The returned locals `_y.4` and `_x.7` of the join body have the generated representation
`uint8_t` of `joinLit`'s result type. -/
theorem returnReady {fvarId : FVarId} (fvarId_eq : fvarId = uniqFVarId 3 ∨ fvarId = uniqFVarId 6) :
    ReturnTypeReadiness.ReturnReady directContext internalDeclaration.type fvarId := by
  rcases fvarId_eq with rfl | rfl
  · exact ⟨ImpureType.uint8, .uint8, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
  · exact ⟨ImpureType.uint8, .uint8, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- The framed join body of `joinLit` at the empty Clight tail and no lexical root, on the
trivial invariant, under every continuation and `reserved` blocks. -/
theorem framedJoinBody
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    FramedLocatedRecursiveOn (fun _ => True) checked runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory internalDeclaration.type sourceJoins sourceResult joinTarget.value :=
  LocatedRecursiveWith.scalarLet (certified := programCertificate)
    (functionDeclaration := internalDeclaration) ⟨rfl⟩ literalRefinement rfl (.uint8 0)
    letPreserves_true
    (LocatedRecursiveWith.externCallLet (P := [])
      (primitives_call ▸
        UInt8DecEq.callsRefine_prim checked runtime projectionIds (by decide +kernel)
          (fun _ member => nomatch member))
      decEqCall
      (isTailCall_let_fap decEqCall.value_eq (by kernel_rfl)) (fun _ member => nomatch member)
      (AllocationRemainingFVarReads.callArgumentsSetups_of_variables decEqCall.argumentTypes
        (by simp [decEqCall]))
      (by
        intro arguments state finalState result sourceCall _
        rw [primitives_call] at sourceCall
        obtain ⟨_, _, _, _, rfl⟩ := UInt8DecEq.exists_of_prim sourceCall
        exact .scalar (.uint8 _))
      letPreserves_true
      (FramedLocatedRecursive.on _
        (LocatedRecursiveWith.scalarTwoConstructor
          compatibility test_localType
          (by
            intro alternative member
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl <;> kernel_rfl)
          (by
            intro alternative member
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl
            · exact
                LocatedRecursiveWith.returnLocal (fvarId := uniqFVarId 3)
                  (returnReady (.inl rfl))
            · exact FramedLocatedRecursive.of_onTrue <|
                LocatedRecursiveWith.scalarLet
                  (certified := programCertificate) (functionDeclaration := internalDeclaration) ⟨rfl⟩
                  literalRefinement rfl (.uint8 1) letPreserves_true
                  (FramedLocatedRecursive.on _
                    (LocatedRecursiveWith.returnLocal
                      (returnReady (.inr rfl))))))))

/-- The framed join body of `joinLit` at every Clight tail and lexical root, on the trivial
invariant: `LocatedRecursiveWith.scalarLet` for `_x.5 := 0`,
`LocatedRecursiveWith.externCallLet` at `decEqCall` for `_x.6 := UInt8.decEq y _x.5`, and
`LocatedRecursiveWith.scalarTwoConstructor` on `_x.6`, whose arms return `_y.4` or bind
`_x.7 := 1` and return it (`LocatedRecursiveWith.returnLocal`) at the empty tail. -/
theorem framedJoinBodyAt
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    FramedLocatedRecursiveOn (fun _ => True) checked runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory internalDeclaration.type sourceJoins sourceResult joinTarget.value
      clightTail root :=
  LocatedRecursiveWith.scalarLet (certified := programCertificate)
    (functionDeclaration := internalDeclaration) ⟨rfl⟩ literalRefinement rfl (.uint8 0)
    letPreserves_true
    (LocatedRecursiveWith.externCallLet (P := [])
      (primitives_call ▸
        UInt8DecEq.callsRefine_prim checked runtime projectionIds (by decide +kernel)
          (fun _ member => nomatch member))
      decEqCall
      (isTailCall_let_fap decEqCall.value_eq (by kernel_rfl)) (fun _ member => nomatch member)
      (AllocationRemainingFVarReads.callArgumentsSetups_of_variables decEqCall.argumentTypes
        (by simp [decEqCall]))
      (by
        intro arguments state finalState result sourceCall _
        rw [primitives_call] at sourceCall
        obtain ⟨_, _, _, _, rfl⟩ := UInt8DecEq.exists_of_prim sourceCall
        exact .scalar (.uint8 _))
      letPreserves_true
      (LocatedRecursiveWith.scalarTwoConstructor compatibility test_localType
        (by
          intro alternative member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl <;> kernel_rfl)
        (by
          intro alternative member
          rw [← ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
            executionContinuation]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact LocatedRecursiveWith.returnLocal (fvarId := uniqFVarId 3) (returnReady (.inl rfl))
          · exact
              LocatedRecursiveWith.scalarLet (certified := programCertificate)
                (functionDeclaration := internalDeclaration) ⟨rfl⟩ literalRefinement rfl
                (.uint8 1) letPreserves_true
                (LocatedRecursiveWith.returnLocal (returnReady (.inr rfl))))))

/-- The spine joins of `joinLit` at `lexicalRoot` have emitted origins
(`EmittedFunctionSpineJoinOrigins.ofSingleJoin`): the body is the declaration of `_jp.3` before a
join-free `cases`, the join body is join-free, and the hand-written `captureOrigins` gives the
emitted origins of the parameters `b` and `x` and of the join parameter `_y.4`. -/
theorem spineJoinOrigins {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    EmittedFunctionSpineJoinOrigins (placement continuation) lexicalRoot :=
  .ofSingleJoin (placement continuation) lexicalRoot_body joinFree_continuation
    joinFree_joinTarget_value (captureOrigins continuation)

/-- The spine joins of `joinLit` at `lexicalRoot` have emitted origins derived from the function
section certificate (`EmittedFunctionSpineJoinOrigins.ofCertifiedSingleJoin`), with no
hand-written origin: the per-program checks are that the entry of `joinLit` is not boxed and its
parameters are not void (`decide`) and that the root parameters are the declaration parameters
(`rfl`). -/
theorem certifiedSpineJoinOrigins {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    EmittedFunctionSpineJoinOrigins (placement continuation) lexicalRoot :=
  .ofCertifiedSingleJoin functionSectionCertificate (sectionMember continuation)
    (by
      change
        ¬((resolved.context runtime).closureMaxArgs < internalDeclaration.params.size ∧
          information.boxedName = true)
      decide)
    rfl (by decide) lexicalRoot_body joinFree_continuation joinFree_joinTarget_value

/-- Every join declaration of the body of `joinLit` lies on its emission spine
(`CodeJoinsOnSpine`), by the check `CodeJoinsOnSpine.check` (`decide`) and its soundness
`CodeJoinsOnSpine.check_sound`: `_jp.3` heads the body, and its body and the `cases` after it are
join-free. -/
theorem joinsOnSpine : CodeJoinsOnSpine directContext lexicalRoot.body :=
  CodeJoinsOnSpine.check_sound directContext lexicalRoot.body (by decide)

/-- The check rejects a join declared inside a `cases` alternative, which is off the emission
spine. -/
theorem joinsOnSpine_check_nested :
    CodeJoinsOnSpine.check directContext
        (.cases (.mk ``Bool (.const ``Bool []) (uniqFVarId 1)
          #[.default (.jp joinTarget (.return (uniqFVarId 2)))])) =
      false := by
  decide

/-- Every join declared by a history along the lexical spine of `joinLit` at `lexicalRoot` is
declared on the emission spine of its body
(`LexicalSpine.declaredJoinOnSpine_of_joinsOnSpine` at `joinsOnSpine`). -/
theorem spineJoinsDeclaredOnSpine {globals : GlobalInfo} {limits : RuntimeLimits}
    {scope : LeanCodegen.Scope} {joins : JoinEnv} {history : JoinHistory globals limits scope joins}
    {code : Code .impure} (spine : LexicalSpine (some lexicalRoot) history code)
    {capture : Σ scope joins, JoinHistory globals limits scope joins}
    {declared : FunDecl .impure} (declares : history.Declares capture declared) :
    DeclaredJoinOnSpine directContext declared lexicalRoot.body :=
  LexicalSpine.declaredJoinOnSpine_of_joinsOnSpine joinsOnSpine spine declares

/-- The spine joins of `joinLit` at `lexicalRoot` have emitted origins from the general
`EmittedFunctionSpineJoinOrigins.ofCertifiedJoinsOnSpine`, which does not depend on the number of
joins: the per-program checks are those of `certifiedSpineJoinOrigins` and `joinsOnSpine`. -/
theorem joinsOnSpineOrigins {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    EmittedFunctionSpineJoinOrigins (placement continuation) lexicalRoot :=
  .ofCertifiedJoinsOnSpine functionSectionCertificate (sectionMember continuation)
    (by
      change
        ¬((resolved.context runtime).closureMaxArgs < internalDeclaration.params.size ∧
          information.boxedName = true)
      decide)
    rfl (by decide) joinsOnSpine

/-- The structural jump environment of `joinLit` at `lexicalRoot`, from the general
`JumpStructuralEnvironment.ofSpineJoinOrigins` at the function section certificate
`functionSectionCertificate`, the section member `sectionMember` and the certificate-derived
`joinsOnSpineOrigins`. -/
theorem spineJumpEnvironment
    {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (functionContinuation : ClightSemantics.Continuation (clightModel program runtime)) :
    JumpStructuralEnvironment program runtime projectionIds directContext lowered
      functionContinuation (some lexicalRoot) :=
  .ofSpineJoinOrigins functionSectionCertificate (sectionMember functionContinuation)
    (joinsOnSpineOrigins functionContinuation)

/-- Every jump of `joinLit`'s body to `_jp.3`, at the root `lexicalRoot` and every Clight tail:
`framedJumpRecursiveOnAt` at `spineJumpEnvironment`, `programEnvironment` and `lp64BoxHeader`,
with the framed join body `framedJoinBody` anchored at the root. -/
theorem framedJump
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
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    FramedLocatedRecursiveOn (fun _ => True) checked runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory internalDeclaration.type (JoinEnv.empty.insert joinTarget)
      sourceResult (.jmp (uniqFVarId 7) arguments) clightTail (some lexicalRoot) := by
  obtain ⟨header⟩ := lp64BoxHeader
  exact
    (spineJumpEnvironment projectionIds functionContinuation).framedJumpRecursiveOnAt
      (programEnvironment runtime functionContinuation) header
      (fun {_} _ => jumpPreserves_true)
      fun {_} lookup {_} _ {_ _ _ _} bodyLowering => by
        obtain rfl := joinTarget_of_lookup lookup
        rw [bodyLowering.lowering.clightJoins_eq_nil joinTarget_emitJoinPoints]
        exact
          FramedLocatedRecursiveOn.anchor
            (framedJoinBody primitives_call literalRefinement)
            _

/-- **The framed body of `joinLit`**, at the root `lexicalRoot` and every Clight tail: the join
declaration (`joinPoint`), then the `if` on `b` before that tail (`scalarTwoConstructor`), whose
arms jump to `_jp.3` with `x` or bind `_x.8 := 3` (`LocatedRecursiveWith.scalarLet`) and jump with
it.
-/
theorem framedRecursive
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
  FramedLocatedRecursiveOn.joinPoint
    (LocatedRecursiveWith.scalarTwoConstructor compatibility b_localType
      (by
        intro alternative member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> kernel_rfl)
      (by
        intro alternative member
        rw [← ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
          executionContinuation]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact framedJump primitives_call literalRefinement
        · exact
            LocatedRecursiveWith.scalarLet (certified := programCertificate)
              (functionDeclaration := internalDeclaration) ⟨rfl⟩ literalRefinement rfl
              (.uint8 3) letPreserves_true (framedJump primitives_call literalRefinement)))

/-- The exact body certificate of `joinLit`'s generated function at the framed result relation:
for `reserved` blocks valid in `rootMemory`, avoided by `rootAllocation`, below its target frontier,
not blocks of the entry locals, and preserved by the entry memory, every source execution of the
body from the entry state returns in a memory that preserves them, with a returned value of the
generated type of `joinLit`'s result type. -/
theorem framedBodyCertificate
    {runtime : Concrete.Runtime.Interface}
    (primitives : LeanCodegen.Runtime.Primitives)
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {b : Bool} {x : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function
        [.int b.toUInt8.toUInt32, .int x.toUInt32]
        initialMemory entryLocals entryTemps entryMemory)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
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
      (framedRecursive primitives_call literalRefinement) reservedValid rootAvoids rootBelow
      localsUnreserved (entryState_typed b x) trivial rootExtension rootFrame sourceExecution

/-- The framed body certificate at the primitives of `joinLit`, whose calls are the modeled
externs and whose literal steps are the concrete literal relation. -/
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
        (boolByteEntryState b x) code sourceResult (placement continuation)) :=
  framedBodyCertificate primitives primitives_call (fun _ _ _ _ literal => literal) projectionIds
    continuation entry reservedValid rootAvoids rootBelow localsUnreserved rootExtension rootFrame
    sourceExecution

end

end LeanCodegenTest.Body.ShapedJoin
