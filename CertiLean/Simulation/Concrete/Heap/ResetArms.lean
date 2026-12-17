/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Cases.Check
import CertiLean.Simulation.Concrete.Cases.IfJoins
import CertiLean.Simulation.Concrete.Heap.ResetDeleteToken

/-!
# The arms of a reset block body with two local join points

Lean's reset expansion can give the body of `jp resetjp t f := body` two local join points, one
that reuses the token `t` and one that allocates afresh, and arms of byte `cases` blocks that end
either with a jump to the first or with `del t` and a jump to the second.
`ResetArmsReady directContext token keepJoin deleteJoin code` says that `code` has this shape.

* `ResetArmsReady.emitJoinPoints_eq`: such arms emit no join point.
* `checkResetArms_sound`: arms that pass the check `checkResetArms` have this shape.
* `LocatedEntryRelation.countedResetArmsRecursive`: the counted simulation of such arms from the
  entry fact of the reset block, given those of the two jumps: the jump that reuses the token at
  that entry fact, and the jump that allocates afresh at the covered fact of the other owned
  locals, which `del t` reaches (`LocatedEntryRelation.countedResetTokenDeleteRecursive`); the
  byte `cases` blocks keep the state (`LocatedRecursiveWith.scalarIfJoins`);
  `countedResetArmsRecursiveWith`: the same simulation under one further entry premise that
  survives the source erasure and the free of a block of no live object.

It holds for every program, context, frame, token, flag, pair of join points, arms, headroom,
lexical root and Clight tail.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge

/-- `ResetArmsReady directContext token keepJoin deleteJoin code`: `code` is a tree of byte `cases`
blocks that the emitter lowers to `if`s (`caseAlternativesUseSwitch alternatives = false`) whose
leaves either jump to `keepJoin` with no argument, or delete `token` and then jump to `deleteJoin`
with no argument. -/
inductive ResetArmsReady (directContext : Direct.Context) (token keepJoin deleteJoin : FVarId) :
    Code .impure → Prop where
  /-- The jump to the join point that reuses the token. -/
  | keep : ResetArmsReady directContext token keepJoin deleteJoin (.jmp keepJoin #[])
  /-- The deletion of the token and the jump to the join point that allocates afresh. -/
  | delete :
      ResetArmsReady directContext token keepJoin deleteJoin (.del token (.jmp deleteJoin #[]))
  /-- A `cases` block on a byte whose arms are ready. -/
  | cases {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (arms : ∀ alternative ∈ alternatives,
        ResetArmsReady directContext token keepJoin deleteJoin alternative.getCode) :
      ResetArmsReady directContext token keepJoin deleteJoin
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))

/-- The arms of a reset block body emit no join point, for every emitter context, token, pair of
join points and code: a `cases` block and a jump emit none, and `del` emits those of its
continuation, a jump. -/
theorem ResetArmsReady.emitJoinPoints_eq {directContext : Direct.Context}
    {token keepJoin deleteJoin : FVarId} {code : Code .impure}
    (ready : ResetArmsReady directContext token keepJoin deleteJoin code) :
    Direct.emitJoinPoints directContext code = .ok [] := by
  cases ready <;> simp [Direct.emitJoinPoints, Pure.pure, Except.pure]

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- Whether `code` passes for `ResetArmsReady directContext token keepJoin deleteJoin` within
`fuel` nested `cases` blocks: a jump to `keepJoin` with no argument, `del token` before a jump to
`deleteJoin` with no argument, or a `cases` block on a byte that the emitter lowers to `if`s whose
arms pass. The locals are compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`). -/
def checkResetArms (directContext : Direct.Context) (token keepJoin deleteJoin : FVarId) :
    Nat → Code .impure → Bool
  | 0, _ => false
  | _ + 1, .jmp target arguments => target == keepJoin && arguments.isEmpty
  | _ + 1, .del object (.jmp target arguments) =>
      object == token && target == deleteJoin && arguments.isEmpty
  | fuel + 1, .cases (.mk _ _ discriminant ⟨alternatives⟩) =>
      CasesLineReady.isUInt8 (directContext.localType discriminant) &&
        !caseAlternativesUseSwitch alternatives &&
        alternatives.all fun alternative =>
          checkResetArms directContext token keepJoin deleteJoin fuel alternative.getCode
  | _ + 1, _ => false

/-- Code that passes `checkResetArms` is `ResetArmsReady`, for every context, token, join points,
fuel and code. -/
theorem checkResetArms_sound {directContext : Direct.Context} {token keepJoin deleteJoin : FVarId} :
    ∀ {fuel : Nat} {code : Code .impure},
      checkResetArms directContext token keepJoin deleteJoin fuel code = true →
        ResetArmsReady directContext token keepJoin deleteJoin code
  | 0, _, checked => by simp [checkResetArms] at checked
  | fuel + 1, code, checked => by
      unfold checkResetArms at checked
      split at checked
      · omega
      · simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at checked
        obtain ⟨rfl, rfl⟩ := checked
        exact .keep
      · simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at checked
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := checked
        exact .delete
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at checked
        obtain ⟨⟨typed, route⟩, arms⟩ := checked
        exact .cases (CasesLineReady.eq_of_isUInt8 typed) route fun alternative member =>
          checkResetArms_sound (arms alternative member)
      · cases checked

end ByteComparisons

section Counted

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/-- `LocatedEntryRelation.countedResetArmsRecursive` under one further entry premise `extra` of
both jumps and of the arms, for every `extra` that survives the source erasure (`KeepsErase`,
`extraErase`) and the free of a block of no live object (`KeepsFree`, `extraFree`): `del token`
is `LocatedEntryRelation.countedResetTokenDeleteRecursiveWith`, and the byte `cases` blocks keep
every entry premise (`LocatedRecursiveWith.scalarIfJoins`). -/
theorem LocatedEntryRelation.countedResetArmsRecursiveWith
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
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation callContinuation :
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
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag keepJoin deleteJoin : FVarId} {code : Code .impure}
    {headroom : Nat} {root : Option LexicalRoot}
    {keep : Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (keepDelete :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        keep source → source.read token = some value →
          CertiLean.Runtime.DeleteObject value source later → keep later)
    (extraErase : KeepsErase extra)
    (extraFree : KeepsFree extra)
    (arms : ResetArmsReady directContext token keepJoin deleteJoin code)
    (keepRecursive :
      ∀ {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {clightTail : List Clight.Statement},
        executionContinuation.callContinuation = callContinuation →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives projectionIds directContext lowered functionContinuation
            executionContinuation targetLocals rootAllocation sourceJoins sourceResult
            resultRelation (.jmp keepJoin #[]) clightTail root
            (entryPremises :=
              [CountsReady headroom,
                fun _ state _ =>
                  ResetReuseEntryHeldCells directContext frame held masked indices size token flag
                      [] state ∧ keep state ∧
                    (state.read flag = some (.scalar (.uint8 1)) →
                      state.read token = some CertiLean.Runtime.Value.erased),
                extra]))
    (deleteRecursive :
      ∀ {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {clightTail : List Clight.Statement},
        executionContinuation.callContinuation = callContinuation →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives projectionIds directContext lowered functionContinuation
            executionContinuation targetLocals rootAllocation sourceJoins sourceResult
            resultRelation (.jmp deleteJoin #[]) clightTail root
            (entryPremises :=
              [CountsReady headroom, fun _ later _ => CoveredFact frame held later ∧ keep later,
                extra]))
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    (call : executionContinuation.callContinuation = callContinuation) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation code clightTail root
      (entryPremises :=
        [CountsReady headroom,
          fun _ state _ =>
            ResetReuseEntryHeldCells directContext frame held masked indices size token flag []
                state ∧ keep state ∧
              (state.read flag = some (.scalar (.uint8 1)) →
                state.read token = some CertiLean.Runtime.Value.erased),
          extra]) := by
  induction arms generalizing executionContinuation clightTail with
  | keep => exact keepRecursive call
  | delete =>
      exact LocatedEntryRelation.countedResetTokenDeleteRecursiveWith includes
        decrementRefinement checkedProgramInput header functionNames keepDelete extraErase
        extraFree (deleteRecursive call)
  | cases discriminantType route _ ih =>
      refine LocatedRecursiveWith.scalarIfJoins compatibility discriminantType route ?_
      intro alternative member _ _ _ _ lowering
      exact
        ih alternative member
          (executionContinuation :=
            ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          (clightTail := lowering.clightJoins)
          (by rw [ClightSemantics.Continuation.callContinuation_afterSourceSeq]; exact call)

/-- **The counted arms of a reset block body.** Arms `code` with `ResetArmsReady directContext
token keepJoin deleteJoin code` have a counted simulation from the entry fact of a reset block with
no enclosing open cell (`ResetReuseEntryHeldCells` at no open cell, the kept fact `keep`, and the
read of the erased token after the slow arm), under every continuation whose call continuation is
`callContinuation`, at every Clight tail, when the jump to `keepJoin` has one from that entry fact
(`keepRecursive`) and the jump to `deleteJoin` one from the covered fact `CoveredFact frame held`
of the other owned locals and `keep` (`deleteRecursive`), both under every such continuation and
at every Clight tail, for every headroom, result relation, frame, list of owned locals, list of
indices, size, token, flag, lexical root and kept fact that a deletion of the token's value keeps
(`keepDelete`). A jump to `keepJoin` is `keepRecursive`, `del token` before the jump to
`deleteJoin` is `LocatedEntryRelation.countedResetTokenDeleteRecursive` before `deleteRecursive`,
and a byte `cases` block is `LocatedRecursiveWith.scalarIfJoins`, whose arms run under the
continuation of the `if` followed by the tail, which has the same call continuation. -/
theorem LocatedEntryRelation.countedResetArmsRecursive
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
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation callContinuation :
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
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag keepJoin deleteJoin : FVarId} {code : Code .impure}
    {headroom : Nat} {root : Option LexicalRoot}
    {keep : Runtime.State → Prop}
    (keepDelete :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        keep source → source.read token = some value →
          CertiLean.Runtime.DeleteObject value source later → keep later)
    (arms : ResetArmsReady directContext token keepJoin deleteJoin code)
    (keepRecursive :
      ∀ {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {clightTail : List Clight.Statement},
        executionContinuation.callContinuation = callContinuation →
          CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
            lowered functionContinuation executionContinuation targetLocals rootAllocation
            reserved rootMemory sourceJoins sourceResult resultRelation headroom
            (fun state =>
              ResetReuseEntryHeldCells directContext frame held masked indices size token flag []
                state ∧ keep state ∧
              (state.read flag = some (.scalar (.uint8 1)) →
                state.read token = some CertiLean.Runtime.Value.erased))
            (.jmp keepJoin #[]) root clightTail)
    (deleteRecursive :
      ∀ {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {clightTail : List Clight.Statement},
        executionContinuation.callContinuation = callContinuation →
          CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
            lowered functionContinuation executionContinuation targetLocals rootAllocation
            reserved rootMemory sourceJoins sourceResult resultRelation headroom
            (fun later => CoveredFact frame held later ∧ keep later) (.jmp deleteJoin #[]) root
            clightTail)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    (call : executionContinuation.callContinuation = callContinuation) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (fun state =>
        ResetReuseEntryHeldCells directContext frame held masked indices size token flag []
          state ∧ keep state ∧
        (state.read flag = some (.scalar (.uint8 1)) →
          state.read token = some CertiLean.Runtime.Value.erased))
      code root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (LocatedEntryRelation.countedResetArmsRecursiveWith includes decrementRefinement
      checkedProgramInput header functionNames compatibility keepDelete
      (by unfold KeepsErase; intros; trivial) (by unfold KeepsFree; intros; trivial) arms
      (fun call => LocatedRecursiveWith.withTrue_iff.mpr (keepRecursive call))
      (fun call => LocatedRecursiveWith.withTrue_iff.mpr (deleteRecursive call)) call)

end Counted

end CertiLean.CompCert.V318.Concrete.Runtime
