/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Callee
public import CertiLean.Simulation.Concrete.Body.Scalar.Shaped

import all Lean.Compiler.LCNF.Basic

/-!
# Byte `cases` trees over leaves

`ByteCasesTree directContext leaf code`: `code` is a tree of `cases` on byte locals, each lowered
to a C `if` or a C `switch`, whose leaves satisfy `leaf`. A body whose once reads sit in the arms
of its `cases` (`let x := c; return x` in each arm) is such a tree over leaves that start with once
reads.

* `ByteCasesTree.emitJoinPoints_eq`: a tree emits no join point outside its arms when no leaf does.
* `ByteCasesTree.located`: a tree has the recursive simulation `LocatedRecursiveWith` at a root
  frame, an invariant and a result relation, from every execution continuation with the same call
  continuation, when every leaf has it (`LocatedRecursiveWith.scalarIf`,
  `LocatedRecursiveWith.byteSwitchRecursive`).
* `LocatedRecursiveWith.widenFrame`: a simulation at the root frame of a set `kept` of blocks is
  one at the root frame of every larger set, with the same result relation.

Every program, runtime, frame, invariant, result relation and leaf predicate.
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
`ByteCasesTree directContext leaf code`: `code` satisfies `leaf`, or it is a `cases` on a local
of `directContext` whose type emits as `uint8_t`, lowered to a C `if` (`scalarIf`, on a local of
LCNF type `UInt8`) or to a C `switch` (`scalarSwitch`), each of whose alternatives is such a tree.
-/
inductive ByteCasesTree (directContext : Direct.Context) (leaf : Code .impure → Prop) :
    Code .impure → Prop
  /-- A leaf. -/
  | leaf {code : Code .impure} (holds : leaf code) : ByteCasesTree directContext leaf code
  /-- A `cases` lowered to a C `if` on a byte local, whose arms are trees. -/
  | scalarIf
      {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (arms : ∀ alternative ∈ alternatives, ByteCasesTree directContext leaf alternative.getCode) :
      ByteCasesTree directContext leaf
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- A `cases` lowered to a C `switch` on a local whose type emits as `uint8_t`, whose arms are
  trees. -/
  | scalarSwitch
      {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)} {discriminantType : Expr}
      (route : caseAlternativesUseSwitch alternatives = true)
      (discriminantLookup : directContext.localType discriminant = some discriminantType)
      (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
      (arms : ∀ alternative ∈ alternatives, ByteCasesTree directContext leaf alternative.getCode) :
      ByteCasesTree directContext leaf
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))

/-- A tree whose leaves emit no join point emits none: a `cases` emits no join point outside its
arms. -/
theorem ByteCasesTree.emitJoinPoints_eq {directContext : Direct.Context}
    {leaf : Code .impure → Prop} {code : Code .impure}
    (tree : ByteCasesTree directContext leaf code)
    (leafJoins : ∀ code, leaf code → Direct.emitJoinPoints directContext code = .ok []) :
    Direct.emitJoinPoints directContext code = .ok [] := by
  cases tree with
  | leaf holds => exact leafJoins _ holds
  | scalarIf => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | scalarSwitch => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]

section Located

variable
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/--
**A byte `cases` tree over simulated leaves.** Let `leaf` be a predicate on code whose members
emit no join point (`leafJoins`) and, when their returns are ready at `resultType`, have the
recursive simulation `LocatedRecursiveWith` at the root frame `⟨reserved, rootMemory, returnType⟩`,
the invariant `invariant` and the result relation `resultRelation` from every execution
continuation with the call continuation of `executionContinuation` (`leafRecursive`). Then every
tree over `leaf` (`ByteCasesTree`) whose returns are ready at `resultType` has it, from every such
continuation: the `if` of a tree runs its arm under the same continuation
(`LocatedRecursiveWith.scalarIf`, which needs `compatibility`), and the `switch` under a
continuation with the same call continuation (`LocatedRecursiveWith.byteSwitchRecursive`).
-/
theorem ByteCasesTree.located {leaf : Code .impure → Prop} {resultType : Expr}
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (leafJoins : ∀ code, leaf code → Direct.emitJoinPoints directContext code = .ok [])
    (leafRecursive :
      ∀ code, leaf code → ReturnTypeReadiness.CodeReady directContext resultType code →
        ∀ armContinuation : ClightSemantics.Continuation (clightModel program runtime),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
            runtime primitives projectionIds directContext lowered functionContinuation
            armContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
            code)
    {code : Code .impure} (tree : ByteCasesTree directContext leaf code) :
    ReturnTypeReadiness.CodeReady directContext resultType code →
      ∀ armContinuation : ClightSemantics.Continuation (clightModel program runtime),
        armContinuation.callContinuation = executionContinuation.callContinuation →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
          runtime primitives projectionIds directContext lowered functionContinuation
          armContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
          code := by
  induction tree with
  | leaf holds => exact leafRecursive _ holds
  | scalarIf discriminantType route arms armsRecursive =>
      exact fun returns armContinuation same =>
        LocatedRecursiveWith.scalarIf compatibility discriminantType route
          (fun alternative member => (arms alternative member).emitJoinPoints_eq leafJoins)
          (fun alternative member =>
            armsRecursive alternative member (returns.alternative member)
              (ClightSemantics.Continuation.afterSourceSeq [] armContinuation) same)
  | scalarSwitch route discriminantLookup uint8 arms armsRecursive =>
      exact fun returns armContinuation same =>
        LocatedRecursiveWith.byteSwitchRecursive discriminantLookup uint8 route
          (fun alternative member => (arms alternative member).emitJoinPoints_eq leafJoins)
          (fun alternative member nextContinuation nextSame =>
            armsRecursive alternative member (returns.alternative member) nextContinuation
              (nextSame.trans same))

end Located

/--
**Widening the root frame.** A recursive simulation `LocatedRecursiveWith` at the root frame
`⟨kept, rootMemory, returnType⟩` is one at the root frame `⟨reserved, rootMemory, returnType⟩` of
every set `reserved` of blocks containing `kept`, with the same result relation: the root premises
at `reserved` give those at `kept`, and a memory preserving the `reserved` blocks preserves the
`kept` blocks (`Memory.State.PreservesReservedBlocks.mono`).
-/
theorem LocatedRecursiveWith.widenFrame
    {invariant : Option (Runtime.State → Prop)} {program : CheckedProgram}
    {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {kept reserved : Block → Prop}
    {rootMemory : Memory.State} {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (keptReserved : ∀ block, kept block → reserved block)
    (recursive :
      LocatedRecursiveWith (some ⟨kept, rootMemory, returnType⟩) invariant program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root :=
  LocatedRecursiveWith.intro fun {_ _ _ targetMemory _} premises located sourceTyped holds
      rootExtension preserved sourceExecution => by
    change rootMemory.PreservesReservedBlocks reserved targetMemory at preserved
    exact recursive.elim
      ⟨fun block isKept => premises.1 block (keptReserved block isKept),
        fun address below isKept => premises.2.1 address below (keptReserved _ isKept),
        premises.2.2.1,
        fun lookup isKept => premises.2.2.2 lookup (keptReserved _ isKept)⟩
      located sourceTyped holds rootExtension (preserved.mono keptReserved) sourceExecution

end CertiLean.CompCert.V318.Concrete.Runtime
