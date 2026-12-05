/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.Compiler.LCNF.ElimDead
import LeanCodegen.Passes.Boxing.Simulation

/-!
# Traces of dead-local elimination

A transparent specification of Lean's impure `elimDeadVars` pass and the semantic
resources for its rewrites. `deadLetValueSafeToElim`, `deadCollectArg`,
`deadCollectArgs` and `deadCollectLetValue` restate the decisions and
used-local updates. `DeadCodePlan` is a proof-carrying structural plan from source to
target code, `LetValue.StateNeutral` names the let values the closed certificate may
erase, and `DeadCodeTrace` is an exact trace of the backward used-local analysis, with
`DeadCodeTrace.Captured` for the live sets captured by retained joins.
`DeadCodeTrace.run` executes the analysis with fuel and returns the transformed code
with its trace (`DeadCodeTrace.Output`).

`DeadEliminationRefinement` is the semantic refinement of one rewrite, stated against
the explicit-boxing result relation. It is reflexive, transitive and closed under
retained instructions and cases, using execution inversions such as
`Exec.objectSet_iff`. `DeadCodePlan.Resources` and the trace-indexed
`DeadCodeTrace.Resources`, with resources for alternatives and arm selection, collect
these refinements through smart constructors.
-/

namespace LeanCodegen

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/--
Transparent specification of the impure `LetValue.safeToElim` decision used by
Lean 4.35's `elimDeadVars` pass.
-/
def deadLetValueSafeToElim : LetValue .impure → Bool
  | .ctor ..
  | .reset ..
  | .reuse ..
  | .oproj ..
  | .uproj ..
  | .sproj ..
  | .lit ..
  | .pap ..
  | .box ..
  | .unbox ..
  | .erased
  | .isShared .. => true
  | .fap _ arguments => arguments.isEmpty
  | .fvar .. => false

/--
Transparent specification of the used-local update for one impure argument.
-/
def deadCollectArg
    (used : UsedLocalDecls) : Arg .impure → UsedLocalDecls
  | .fvar fvarId => used.insert fvarId
  | .erased => used

/--
Transparent specification of the left-to-right used-local update for an
argument array.
-/
def deadCollectArgs
    (used : UsedLocalDecls)
    (arguments : Array (Arg .impure)) : UsedLocalDecls :=
  arguments.foldl (init := used) deadCollectArg

/--
Transparent specification of the used-local update for one impure let value.
-/
def deadCollectLetValue
    (used : UsedLocalDecls) : LetValue .impure → UsedLocalDecls
  | .lit _
  | .erased =>
      used
  | .fvar fvarId arguments =>
      deadCollectArgs (used.insert fvarId) arguments
  | .ctor _ arguments =>
      deadCollectArgs used arguments
  | .oproj _ fvarId
  | .uproj _ fvarId
  | .sproj _ _ fvarId
  | .reset _ fvarId
  | .box _ fvarId
  | .unbox fvarId
  | .isShared fvarId =>
      used.insert fvarId
  | .fap _ arguments
  | .pap _ arguments =>
      deadCollectArgs used arguments
  | .reuse fvarId _ _ arguments =>
      deadCollectArgs (used.insert fvarId) arguments

mutual

  /--
  A proof-carrying structural plan for Lean 4.35's impure dead-local
  elimination.

  Retained instructions preserve their syntax. Erased lets and
  field writes expose the exact source node that is skipped. Join points and
  cases retain recursive source-to-target plans even though their semantic
  control-flow obligations are discharged separately.
  -/
  inductive DeadCodePlan : Code .impure → Code .impure → Type where
    | keepLet
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.let decl sourceNext)
          (.let decl targetNext)
    | eraseLet
        (hsafe : deadLetValueSafeToElim decl.value = true)
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.let decl sourceNext)
          targetNext
    | keepJoin
        (hbody : DeadCodePlan sourceBody targetBody)
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.jp
            (.mk joinId binderName params type sourceBody)
            sourceNext)
          (.jp
            (.mk joinId binderName params type targetBody)
            targetNext)
    | eraseJoin
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.jp decl sourceNext)
          targetNext
    | jump :
        DeadCodePlan
          (.jmp joinId arguments)
          (.jmp joinId arguments)
    | cases
        (halts : DeadAltsPlan sourceAlts targetAlts) :
        DeadCodePlan
          (.cases <| .mk typeName resultType discr sourceAlts.toArray)
          (.cases <| .mk typeName resultType discr targetAlts.toArray)
    | return :
        DeadCodePlan
          (.return fvarId)
          (.return fvarId)
    | unreachable :
        DeadCodePlan
          (.unreach type)
          (.unreach type)
    | keepObjectSet
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.oset objectId index value sourceNext)
          (.oset objectId index value targetNext)
    | eraseObjectSet
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.oset objectId index value sourceNext)
          targetNext
    | keepUSizeSet
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.uset objectId index valueId sourceNext)
          (.uset objectId index valueId targetNext)
    | eraseUSizeSet
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.uset objectId index valueId sourceNext)
          targetNext
    | keepScalarSet
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.sset objectId index offset valueId type sourceNext)
          (.sset objectId index offset valueId type targetNext)
    | eraseScalarSet
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.sset objectId index offset valueId type sourceNext)
          targetNext
    | setTag
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.setTag objectId tag sourceNext)
          (.setTag objectId tag targetNext)
    | increment
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.inc objectId count check persistent sourceNext)
          (.inc objectId count check persistent targetNext)
    | decrement
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.dec objectId count check persistent objects sourceNext)
          (.dec objectId count check persistent objects targetNext)
    | delete
        (hnext : DeadCodePlan sourceNext targetNext) :
        DeadCodePlan
          (.del objectId sourceNext)
          (.del objectId targetNext)

  /-- Recursive dead-local plan for one case alternative. -/
  inductive DeadAltPlan : Alt .impure → Alt .impure → Type where
    | constructor
        (hcode : DeadCodePlan sourceCode targetCode) :
        DeadAltPlan
          (.ctorAlt info sourceCode)
          (.ctorAlt info targetCode)
    | default
        (hcode : DeadCodePlan sourceCode targetCode) :
        DeadAltPlan
          (.default sourceCode)
          (.default targetCode)

  /-- Pointwise dead-local plan for an alternative list. -/
  inductive DeadAltsPlan :
      List (Alt .impure) → List (Alt .impure) → Type where
    | nil :
        DeadAltsPlan [] []
    | cons
        (hhead : DeadAltPlan sourceHead targetHead)
        (htail : DeadAltsPlan sourceTail targetTail) :
        DeadAltsPlan
          (sourceHead :: sourceTail)
          (targetHead :: targetTail)

end

/--
The concrete state-neutral impure let values accepted by the closed
dead-local certificate.

Allocating literals and boxes, calls, constructor allocation, reset, and
reuse are intentionally absent. They require the stronger address-embedding
observation relation rather than literal heap equality.
-/
inductive LetValue.StateNeutral : LetValue .impure → Prop where
  | erased :
      LetValue.StateNeutral .erased
  | objectProjection (index : Nat) (objectId : FVarId) :
      LetValue.StateNeutral (.oproj index objectId)
  | usizeProjection (index : Nat) (objectId : FVarId) :
      LetValue.StateNeutral (.uproj index objectId)
  | scalarProjection
      (wordIndex offset : Nat) (objectId : FVarId) :
      LetValue.StateNeutral (.sproj wordIndex offset objectId)
  | unbox (valueId : FVarId) :
      LetValue.StateNeutral (.unbox valueId)
  | isShared (valueId : FVarId) :
      LetValue.StateNeutral (.isShared valueId)

/--
Transparent proof-producing classifier for the concrete state-neutral
impure let values.
-/
def LetValue.checkStateNeutral :
    (value : LetValue .impure) →
      Except String (PLift (LetValue.StateNeutral value))
  | .erased =>
      .ok ⟨.erased⟩
  | .oproj index objectId =>
      .ok ⟨.objectProjection index objectId⟩
  | .uproj index objectId =>
      .ok ⟨.usizeProjection index objectId⟩
  | .sproj wordIndex offset objectId =>
      .ok ⟨.scalarProjection wordIndex offset objectId⟩
  | .unbox valueId =>
      .ok ⟨.unbox valueId⟩
  | .isShared valueId =>
      .ok ⟨.isShared valueId⟩
  | .lit _
  | .fvar _ _
  | .ctor _ _
  | .reset _ _
  | .fap _ _
  | .pap _ _
  | .reuse _ _ _ _
  | .box _ _ =>
      .error "let value is not state-neutral"

mutual

  /--
  A proof-carrying execution trace for Lean 4.35's backward used-local
  analysis.

  The first set is the state before visiting the source code. The second set
  is the state after visiting it. Continuations are analyzed before their
  instructions, join continuations before retained join bodies, and case
  alternatives from left to right, matching the state monad.
  -/
  inductive DeadCodeTrace :
      UsedLocalDecls → Code .impure →
        UsedLocalDecls → Code .impure → Type where
    | keepLet
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext)
        (hkeep :
          afterNext.contains decl.fvarId = true ∨
            deadLetValueSafeToElim decl.value = false) :
        DeadCodeTrace start
          (.let decl sourceNext)
          (deadCollectLetValue afterNext decl.value)
          (.let decl targetNext)
    | eraseLet
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext)
        (hunused :
          afterNext.contains decl.fvarId = false)
        (hsafe :
          deadLetValueSafeToElim decl.value = true) :
        DeadCodeTrace start
          (.let decl sourceNext)
          afterNext targetNext
    | keepJoin
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext)
        (hlive :
          afterNext.contains joinId = true)
        (hbody :
          DeadCodeTrace afterNext sourceBody finish targetBody) :
        DeadCodeTrace start
          (.jp
            (.mk joinId binderName params type sourceBody)
            sourceNext)
          finish
          (.jp
            (.mk joinId binderName params type targetBody)
            targetNext)
    | eraseJoin
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext)
        (hdead :
          afterNext.contains decl.fvarId = false) :
        DeadCodeTrace start
          (.jp decl sourceNext)
          afterNext targetNext
    | jump :
        DeadCodeTrace start
          (.jmp joinId arguments)
          (deadCollectArgs (start.insert joinId) arguments)
          (.jmp joinId arguments)
    | cases
        (halts :
          DeadAltsTrace start sourceAlts afterAlts targetAlts) :
        DeadCodeTrace start
          (.cases <| .mk typeName resultType discr sourceAlts.toArray)
          (afterAlts.insert discr)
          (.cases <| .mk typeName resultType discr targetAlts.toArray)
    | return :
        DeadCodeTrace start
          (.return fvarId)
          (start.insert fvarId)
          (.return fvarId)
    | unreachable :
        DeadCodeTrace start
          (.unreach type)
          start
          (.unreach type)
    | keepObjectSet
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext)
        (hlive :
          afterNext.contains objectId = true) :
        DeadCodeTrace start
          (.oset objectId index value sourceNext)
          (deadCollectArg afterNext value)
          (.oset objectId index value targetNext)
    | eraseObjectSet
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext)
        (hdead :
          afterNext.contains objectId = false) :
        DeadCodeTrace start
          (.oset objectId index value sourceNext)
          afterNext targetNext
    | keepUSizeSet
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext)
        (hlive :
          afterNext.contains objectId = true) :
        DeadCodeTrace start
          (.uset objectId index valueId sourceNext)
          (afterNext.insert valueId)
          (.uset objectId index valueId targetNext)
    | eraseUSizeSet
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext)
        (hdead :
          afterNext.contains objectId = false) :
        DeadCodeTrace start
          (.uset objectId index valueId sourceNext)
          afterNext targetNext
    | keepScalarSet
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext)
        (hlive :
          afterNext.contains objectId = true) :
        DeadCodeTrace start
          (.sset objectId index offset valueId type sourceNext)
          (afterNext.insert valueId)
          (.sset objectId index offset valueId type targetNext)
    | eraseScalarSet
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext)
        (hdead :
          afterNext.contains objectId = false) :
        DeadCodeTrace start
          (.sset objectId index offset valueId type sourceNext)
          afterNext targetNext
    | setTag
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext) :
        DeadCodeTrace start
          (.setTag objectId tag sourceNext)
          (afterNext.insert objectId)
          (.setTag objectId tag targetNext)
    | increment
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext) :
        DeadCodeTrace start
          (.inc objectId count check persistent sourceNext)
          (afterNext.insert objectId)
          (.inc objectId count check persistent targetNext)
    | decrement
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext) :
        DeadCodeTrace start
          (.dec objectId count check persistent objects sourceNext)
          (afterNext.insert objectId)
          (.dec objectId count check persistent objects targetNext)
    | delete
        (hnext :
          DeadCodeTrace start sourceNext afterNext targetNext) :
        DeadCodeTrace start
          (.del objectId sourceNext)
          (afterNext.insert objectId)
          (.del objectId targetNext)

  /-- Used-local trace for one case alternative. -/
  inductive DeadAltTrace :
      UsedLocalDecls → Alt .impure →
        UsedLocalDecls → Alt .impure → Type where
    | constructor
        (hcode :
          DeadCodeTrace start sourceCode finish targetCode) :
        DeadAltTrace start
          (.ctorAlt info sourceCode)
          finish
          (.ctorAlt info targetCode)
    | default
        (hcode :
          DeadCodeTrace start sourceCode finish targetCode) :
        DeadAltTrace start
          (.default sourceCode)
          finish
          (.default targetCode)

  /--
  Sequential used-local trace for an alternative list.

  `Array.mapMonoM` threads the state left to right, so the tail starts from the
  final state of the head.
  -/
  inductive DeadAltsTrace :
      UsedLocalDecls → List (Alt .impure) →
        UsedLocalDecls → List (Alt .impure) → Type where
    | nil :
        DeadAltsTrace start [] start []
    | cons
        (hhead :
          DeadAltTrace start sourceHead middle targetHead)
        (htail :
          DeadAltsTrace middle sourceTail finish targetTail) :
        DeadAltsTrace start
          (sourceHead :: sourceTail)
          finish
          (targetHead :: targetTail)

end

mutual

  /--
  A local identifier belongs to a live set captured by some retained join in
  a dead-local trace.

  The outer retained join contributes its body's final live set. Recursive
  occurrences account for joins nested in its body, continuation, and case
  alternatives. This gives the closed execution proof one stable protected
  predicate instead of growing it differently along each dynamic jump path.
  -/
  def DeadCodeTrace.Captured :
      {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        DeadCodeTrace start source finish target →
        FVarId → Prop
    | _, _, _, _, .keepLet hnext _, candidateId =>
        DeadCodeTrace.Captured hnext candidateId
    | _, _, _, _, .eraseLet hnext _ _, candidateId =>
        DeadCodeTrace.Captured hnext candidateId
    | _, finish, _, _, .keepJoin hnext _ hbody, candidateId =>
        finish.contains candidateId = true ∨
          DeadCodeTrace.Captured hnext candidateId ∨
          DeadCodeTrace.Captured hbody candidateId
    | _, _, _, _, .eraseJoin hnext _, candidateId =>
        DeadCodeTrace.Captured hnext candidateId
    | _, _, _, _, .jump, _ =>
        False
    | _, _, _, _, .cases halts, candidateId =>
        DeadAltsTrace.Captured halts candidateId
    | _, _, _, _, .return, _ =>
        False
    | _, _, _, _, .unreachable, _ =>
        False
    | _, _, _, _, .keepObjectSet hnext _, candidateId =>
        DeadCodeTrace.Captured hnext candidateId
    | _, _, _, _, .eraseObjectSet hnext _, candidateId =>
        DeadCodeTrace.Captured hnext candidateId
    | _, _, _, _, .keepUSizeSet hnext _, candidateId =>
        DeadCodeTrace.Captured hnext candidateId
    | _, _, _, _, .eraseUSizeSet hnext _, candidateId =>
        DeadCodeTrace.Captured hnext candidateId
    | _, _, _, _, .keepScalarSet hnext _, candidateId =>
        DeadCodeTrace.Captured hnext candidateId
    | _, _, _, _, .eraseScalarSet hnext _, candidateId =>
        DeadCodeTrace.Captured hnext candidateId
    | _, _, _, _, .setTag hnext, candidateId =>
        DeadCodeTrace.Captured hnext candidateId
    | _, _, _, _, .increment hnext, candidateId =>
        DeadCodeTrace.Captured hnext candidateId
    | _, _, _, _, .decrement hnext, candidateId =>
        DeadCodeTrace.Captured hnext candidateId
    | _, _, _, _, .delete hnext, candidateId =>
        DeadCodeTrace.Captured hnext candidateId

  /-- Captured live identifiers inside one case alternative. -/
  def DeadAltTrace.Captured :
      {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        DeadAltTrace start source finish target →
        FVarId → Prop
    | _, _, _, _, .constructor hcode, candidateId =>
        DeadCodeTrace.Captured hcode candidateId
    | _, _, _, _, .default hcode, candidateId =>
        DeadCodeTrace.Captured hcode candidateId

  /-- Captured live identifiers inside an alternative list. -/
  def DeadAltsTrace.Captured :
      {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        DeadAltsTrace start source finish target →
        FVarId → Prop
    | _, _, _, _, .nil, _ =>
        False
    | _, _, _, _, .cons hhead htail, candidateId =>
        DeadAltTrace.Captured hhead candidateId ∨
          DeadAltsTrace.Captured htail candidateId

end

/--
Every live identifier captured by a retained join has a different
name from `binderId`.
-/
def DeadCodeTrace.CapturedExcludesName
    (trace : DeadCodeTrace start source finish target)
    (binderId : FVarId) : Prop :=
  ∀ candidateId, trace.Captured candidateId →
    candidateId.name ≠ binderId.name

mutual

  /-- Forget used-local states from a liveness trace. -/
  def DeadCodeTrace.plan :
      DeadCodeTrace start source finish target →
        DeadCodePlan source target
    | .keepLet hnext _ =>
        .keepLet hnext.plan
    | .eraseLet hnext _ hsafe =>
        .eraseLet hsafe hnext.plan
    | .keepJoin hnext _ hbody =>
        .keepJoin hbody.plan hnext.plan
    | .eraseJoin hnext _ =>
        .eraseJoin hnext.plan
    | .jump =>
        .jump
    | .cases halts =>
        .cases halts.plan
    | .return =>
        .return
    | .unreachable =>
        .unreachable
    | .keepObjectSet hnext _ =>
        .keepObjectSet hnext.plan
    | .eraseObjectSet hnext _ =>
        .eraseObjectSet hnext.plan
    | .keepUSizeSet hnext _ =>
        .keepUSizeSet hnext.plan
    | .eraseUSizeSet hnext _ =>
        .eraseUSizeSet hnext.plan
    | .keepScalarSet hnext _ =>
        .keepScalarSet hnext.plan
    | .eraseScalarSet hnext _ =>
        .eraseScalarSet hnext.plan
    | .setTag hnext =>
        .setTag hnext.plan
    | .increment hnext =>
        .increment hnext.plan
    | .decrement hnext =>
        .decrement hnext.plan
    | .delete hnext =>
        .delete hnext.plan

  /-- Forget used-local states from one alternative trace. -/
  def DeadAltTrace.plan :
      DeadAltTrace start source finish target →
        DeadAltPlan source target
    | .constructor hcode =>
        .constructor hcode.plan
    | .default hcode =>
        .default hcode.plan

  /-- Forget used-local states from an alternative-list trace. -/
  def DeadAltsTrace.plan :
      DeadAltsTrace start source finish target →
        DeadAltsPlan source target
    | .nil =>
        .nil
    | .cons hhead htail =>
        .cons hhead.plan htail.plan

end

/-- Proof-carrying result of the liveness analysis for one code tree. -/
structure DeadCodeTrace.Output
    (start : UsedLocalDecls)
    (source : Code .impure) : Type where
  finish : UsedLocalDecls
  target : Code .impure
  trace : DeadCodeTrace start source finish target

/-- Proof-carrying result of the liveness analysis for one alternative. -/
structure DeadAltTrace.Output
    (start : UsedLocalDecls)
    (source : Alt .impure) : Type where
  finish : UsedLocalDecls
  target : Alt .impure
  trace : DeadAltTrace start source finish target

/-- Proof-carrying result of the liveness analysis for an alternative list. -/
structure DeadAltsTrace.Output
    (start : UsedLocalDecls)
    (source : List (Alt .impure)) : Type where
  finish : UsedLocalDecls
  target : List (Alt .impure)
  trace : DeadAltsTrace start source finish target

mutual

  /--
  Fuel-bounded proof-producing execution of the liveness
  algorithm.

  Every successful result contains the exact transformed code and its complete
  used-local trace. Fuel exhaustion rejects without producing a certificate.
  -/
  def DeadCodeTrace.run :
      Nat → (start : UsedLocalDecls) → (source : Code .impure) →
        Except String (DeadCodeTrace.Output start source)
    | 0, _, _ =>
        .error "dead-local trace fuel exhausted"
    | fuel + 1, start, .let decl sourceNext => do
        let next ← DeadCodeTrace.run fuel start sourceNext
        if hlive : next.finish.contains decl.fvarId = true then
          return ⟨deadCollectLetValue next.finish decl.value,
              .let decl next.target,
              .keepLet next.trace (.inl hlive)⟩
        else if hsafe : deadLetValueSafeToElim decl.value = true then
          have hunused :
              next.finish.contains decl.fvarId = false := by
            cases h : next.finish.contains decl.fvarId <;>
              simp_all
          return ⟨next.finish, next.target,
              .eraseLet next.trace hunused hsafe⟩
        else
          have hunsafe :
              deadLetValueSafeToElim decl.value = false := by
            cases h : deadLetValueSafeToElim decl.value <;>
              simp_all
          return ⟨deadCollectLetValue next.finish decl.value,
              .let decl next.target,
              .keepLet next.trace (.inr hunsafe)⟩
    | fuel + 1, start,
        .jp (.mk joinId binderName params type sourceBody) sourceNext => do
        let next ← DeadCodeTrace.run fuel start sourceNext
        if hlive : next.finish.contains joinId = true then
          let body ← DeadCodeTrace.run fuel next.finish sourceBody
          return ⟨body.finish,
              .jp
                (.mk joinId binderName params type body.target)
                next.target,
              .keepJoin next.trace hlive body.trace⟩
        else
          have hdead :
              next.finish.contains joinId = false := by
            cases h : next.finish.contains joinId <;>
              simp_all
          return ⟨next.finish, next.target,
              .eraseJoin next.trace hdead⟩
    | _fuel + 1, start, .jmp joinId arguments =>
        .ok
          ⟨deadCollectArgs (start.insert joinId) arguments,
            .jmp joinId arguments,
            .jump⟩
    | fuel + 1, start,
        .cases (.mk typeName resultType discr sourceAlts) => do
        let alts ← DeadAltsTrace.run fuel start sourceAlts.toList
        return ⟨alts.finish.insert discr,
            .cases <|
              .mk typeName resultType discr alts.target.toArray,
            .cases alts.trace⟩
    | _fuel + 1, start, .return fvarId =>
        .ok
          ⟨start.insert fvarId, .return fvarId, .return⟩
    | _fuel + 1, start, .unreach type =>
        .ok
          ⟨start, .unreach type, .unreachable⟩
    | fuel + 1, start, .oset objectId index value sourceNext => do
        let next ← DeadCodeTrace.run fuel start sourceNext
        if hlive : next.finish.contains objectId = true then
          return ⟨deadCollectArg next.finish value,
              .oset objectId index value next.target,
              .keepObjectSet next.trace hlive⟩
        else
          have hdead :
              next.finish.contains objectId = false := by
            cases h : next.finish.contains objectId <;>
              simp_all
          return ⟨next.finish, next.target,
              .eraseObjectSet next.trace hdead⟩
    | fuel + 1, start, .uset objectId index valueId sourceNext => do
        let next ← DeadCodeTrace.run fuel start sourceNext
        if hlive : next.finish.contains objectId = true then
          return ⟨next.finish.insert valueId,
              .uset objectId index valueId next.target,
              .keepUSizeSet next.trace hlive⟩
        else
          have hdead :
              next.finish.contains objectId = false := by
            cases h : next.finish.contains objectId <;>
              simp_all
          return ⟨next.finish, next.target,
              .eraseUSizeSet next.trace hdead⟩
    | fuel + 1, start,
        .sset objectId index offset valueId type sourceNext => do
        let next ← DeadCodeTrace.run fuel start sourceNext
        if hlive : next.finish.contains objectId = true then
          return ⟨next.finish.insert valueId,
              .sset objectId index offset valueId type next.target,
              .keepScalarSet next.trace hlive⟩
        else
          have hdead :
              next.finish.contains objectId = false := by
            cases h : next.finish.contains objectId <;>
              simp_all
          return ⟨next.finish, next.target,
              .eraseScalarSet next.trace hdead⟩
    | fuel + 1, start, .setTag objectId tag sourceNext => do
        let next ← DeadCodeTrace.run fuel start sourceNext
        return ⟨next.finish.insert objectId,
            .setTag objectId tag next.target,
            .setTag next.trace⟩
    | fuel + 1, start,
        .inc objectId count check persistent sourceNext => do
        let next ← DeadCodeTrace.run fuel start sourceNext
        return ⟨next.finish.insert objectId,
            .inc objectId count check persistent next.target,
            .increment next.trace⟩
    | fuel + 1, start,
        .dec objectId count check persistent objects sourceNext => do
        let next ← DeadCodeTrace.run fuel start sourceNext
        return ⟨next.finish.insert objectId,
            .dec objectId count check persistent objects next.target,
            .decrement next.trace⟩
    | fuel + 1, start, .del objectId sourceNext => do
        let next ← DeadCodeTrace.run fuel start sourceNext
        return ⟨next.finish.insert objectId,
            .del objectId next.target,
            .delete next.trace⟩

  /-- Fuel-bounded proof-producing analysis of one alternative. -/
  def DeadAltTrace.run :
      Nat → (start : UsedLocalDecls) → (source : Alt .impure) →
        Except String (DeadAltTrace.Output start source)
    | 0, _, _ =>
        .error "dead-local alternative trace fuel exhausted"
    | fuel + 1, start, .ctorAlt info sourceCode => do
        let code ← DeadCodeTrace.run fuel start sourceCode
        return ⟨code.finish, .ctorAlt info code.target,
            .constructor code.trace⟩
    | fuel + 1, start, .default sourceCode => do
        let code ← DeadCodeTrace.run fuel start sourceCode
        return ⟨code.finish, .default code.target,
            .default code.trace⟩

  /-- Fuel-bounded proof-producing analysis of an alternative list. -/
  def DeadAltsTrace.run :
      Nat → (start : UsedLocalDecls) →
        (source : List (Alt .impure)) →
        Except String (DeadAltsTrace.Output start source)
    | 0, _, _ =>
        .error "dead-local alternatives trace fuel exhausted"
    | _fuel + 1, start, [] =>
        .ok ⟨start, [], .nil⟩
    | fuel + 1, start, sourceHead :: sourceTail => do
        let head ← DeadAltTrace.run fuel start sourceHead
        let tail ← DeadAltsTrace.run fuel head.finish sourceTail
        return ⟨tail.finish, head.target :: tail.target,
            .cons head.trace tail.trace⟩

end

/--
Universal semantic refinement for one dead-local rewrite.

The reference result is the pre-boxing execution against which both
post-boxing executions are compared. Quantifying over it lets this theorem
compose directly with the existing explicit-boxing result relation.
-/
structure DeadEliminationRefinement
    (primitives : Primitives)
    (source target : Code .impure) : Prop where
  simulate :
    ∀ {joins : JoinEnv} {state : State}
      {referenceResult sourceResult :
        ExecResult (model primitives.withConcreteBoxing)},
      ExplicitExecResultsRelated primitives
          referenceResult sourceResult →
        Exec (model primitives.withConcreteBoxing)
            joins state source sourceResult →
        ∃ targetResult,
          Exec (model primitives.withConcreteBoxing)
              joins state target targetResult ∧
            ExplicitExecResultsRelated primitives
              referenceResult targetResult

/--
Semantic resources for a structural dead-local plan.

Retained straight-line instructions have compositional smart constructors
below. Removed instructions and control-flow rewrites are admitted only by
supplying their exact semantic refinement.
-/
structure DeadCodePlan.Resources
    (primitives : Primitives)
    {source target : Code .impure}
    (plan : DeadCodePlan source target) : Type where
  semantic : DeadEliminationRefinement primitives source target

/-- Retaining one let evaluation preserves any continuation refinement. -/
theorem DeadEliminationRefinement.keepLet
    {primitives : Primitives}
    {decl : LetDecl .impure}
    {sourceNext targetNext : Code .impure}
    (hnext :
      DeadEliminationRefinement primitives sourceNext targetNext) :
    DeadEliminationRefinement primitives
      (.let decl sourceNext) (.let decl targetNext) := by
  constructor
  intro joins state referenceResult sourceResult hrelated hsource
  obtain ⟨state', value, hvalue, hsourceNext⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp hsource
  obtain ⟨targetResult, htarget, htargetRelated⟩ :=
    hnext.simulate hrelated hsourceNext
  exact
    ⟨targetResult,
      (Exec.let_iff _ _ _ _ _ _).mpr
        ⟨state', value, hvalue, htarget⟩,
      htargetRelated⟩

/-- Retaining an object-field write preserves any continuation refinement. -/
theorem DeadEliminationRefinement.keepObjectSet
    {primitives : Primitives}
    {objectId : FVarId} {index : Nat} {value : Arg .impure}
    {sourceNext targetNext : Code .impure}
    (hnext :
      DeadEliminationRefinement primitives sourceNext targetNext) :
    DeadEliminationRefinement primitives
      (.oset objectId index value sourceNext)
      (.oset objectId index value targetNext) := by
  constructor
  intro joins state referenceResult sourceResult hrelated hsource
  obtain ⟨object, value, state',
      hobject, hvalue, hset, hsourceNext⟩ :=
    (Exec.objectSet_iff _ _ _ _ _ _ _ _).mp hsource
  obtain ⟨targetResult, htarget, htargetRelated⟩ :=
    hnext.simulate hrelated hsourceNext
  exact
    ⟨targetResult,
      (Exec.objectSet_iff _ _ _ _ _ _ _ _).mpr
        ⟨object, value, state', hobject, hvalue, hset, htarget⟩,
      htargetRelated⟩

/-- Retaining a machine-word write preserves any continuation refinement. -/
theorem DeadEliminationRefinement.keepUSizeSet
    {primitives : Primitives}
    {objectId valueId : FVarId} {index : Nat}
    {sourceNext targetNext : Code .impure}
    (hnext :
      DeadEliminationRefinement primitives sourceNext targetNext) :
    DeadEliminationRefinement primitives
      (.uset objectId index valueId sourceNext)
      (.uset objectId index valueId targetNext) := by
  constructor
  intro joins state referenceResult sourceResult hrelated hsource
  obtain ⟨object, value, state',
      hobject, hvalue, hset, hsourceNext⟩ :=
    (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp hsource
  obtain ⟨targetResult, htarget, htargetRelated⟩ :=
    hnext.simulate hrelated hsourceNext
  exact
    ⟨targetResult,
      (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mpr
        ⟨object, value, state', hobject, hvalue, hset, htarget⟩,
      htargetRelated⟩

/-- Retaining a scalar-byte write preserves any continuation refinement. -/
theorem DeadEliminationRefinement.keepScalarSet
    {primitives : Primitives}
    {objectId valueId : FVarId} {index offset : Nat} {type : Expr}
    {sourceNext targetNext : Code .impure}
    (hnext :
      DeadEliminationRefinement primitives sourceNext targetNext) :
    DeadEliminationRefinement primitives
      (.sset objectId index offset valueId type sourceNext)
      (.sset objectId index offset valueId type targetNext) := by
  constructor
  intro joins state referenceResult sourceResult hrelated hsource
  obtain ⟨object, value, state',
      hobject, hvalue, hset, hsourceNext⟩ :=
    (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp hsource
  obtain ⟨targetResult, htarget, htargetRelated⟩ :=
    hnext.simulate hrelated hsourceNext
  exact
    ⟨targetResult,
      (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mpr
        ⟨object, value, state', hobject, hvalue, hset, htarget⟩,
      htargetRelated⟩

/-- Retaining a constructor-tag write preserves any continuation refinement. -/
theorem DeadEliminationRefinement.keepSetTag
    {primitives : Primitives}
    {objectId : FVarId} {tag : Nat}
    {sourceNext targetNext : Code .impure}
    (hnext :
      DeadEliminationRefinement primitives sourceNext targetNext) :
    DeadEliminationRefinement primitives
      (.setTag objectId tag sourceNext)
      (.setTag objectId tag targetNext) := by
  constructor
  intro joins state referenceResult sourceResult hrelated hsource
  obtain ⟨object, state', hobject, hset, hsourceNext⟩ :=
    (Exec.setTag_iff _ _ _ _ _ _ _).mp hsource
  obtain ⟨targetResult, htarget, htargetRelated⟩ :=
    hnext.simulate hrelated hsourceNext
  exact
    ⟨targetResult,
      (Exec.setTag_iff _ _ _ _ _ _ _).mpr
        ⟨object, state', hobject, hset, htarget⟩,
      htargetRelated⟩

/-- Retaining an increment preserves any continuation refinement. -/
theorem DeadEliminationRefinement.keepIncrement
    {primitives : Primitives}
    {objectId : FVarId} {count : Nat} {check persistent : Bool}
    {sourceNext targetNext : Code .impure}
    (hnext :
      DeadEliminationRefinement primitives sourceNext targetNext) :
    DeadEliminationRefinement primitives
      (.inc objectId count check persistent sourceNext)
      (.inc objectId count check persistent targetNext) := by
  constructor
  intro joins state referenceResult sourceResult hrelated hsource
  obtain ⟨value, state', hvalue, hincrement, hsourceNext⟩ :=
    (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp hsource
  obtain ⟨targetResult, htarget, htargetRelated⟩ :=
    hnext.simulate hrelated hsourceNext
  exact
    ⟨targetResult,
      (Exec.increment_iff _ _ _ _ _ _ _ _ _).mpr
        ⟨value, state', hvalue, hincrement, htarget⟩,
      htargetRelated⟩

/-- Retaining a decrement preserves any continuation refinement. -/
theorem DeadEliminationRefinement.keepDecrement
    {primitives : Primitives}
    {objectId : FVarId} {count : Nat} {check persistent : Bool}
    {objects : Option Nat}
    {sourceNext targetNext : Code .impure}
    (hnext :
      DeadEliminationRefinement primitives sourceNext targetNext) :
    DeadEliminationRefinement primitives
      (.dec objectId count check persistent objects sourceNext)
      (.dec objectId count check persistent objects targetNext) := by
  constructor
  intro joins state referenceResult sourceResult hrelated hsource
  obtain ⟨value, state', hvalue, hdecrement, hsourceNext⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp hsource
  obtain ⟨targetResult, htarget, htargetRelated⟩ :=
    hnext.simulate hrelated hsourceNext
  exact
    ⟨targetResult,
      (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mpr
        ⟨value, state', hvalue, hdecrement, htarget⟩,
      htargetRelated⟩

/-- Retaining direct deletion preserves any continuation refinement. -/
theorem DeadEliminationRefinement.keepDelete
    {primitives : Primitives}
    {objectId : FVarId}
    {sourceNext targetNext : Code .impure}
    (hnext :
      DeadEliminationRefinement primitives sourceNext targetNext) :
    DeadEliminationRefinement primitives
      (.del objectId sourceNext)
      (.del objectId targetNext) := by
  constructor
  intro joins state referenceResult sourceResult hrelated hsource
  obtain ⟨value, state', hvalue, hdelete, hsourceNext⟩ :=
    (Exec.delete_iff _ _ _ _ _ _).mp hsource
  obtain ⟨targetResult, htarget, htargetRelated⟩ :=
    hnext.simulate hrelated hsourceNext
  exact
    ⟨targetResult,
      (Exec.delete_iff _ _ _ _ _ _).mpr
        ⟨value, state', hvalue, hdelete, htarget⟩,
      htargetRelated⟩

/-- Identical terminal code validates itself. -/
theorem DeadEliminationRefinement.refl
    {primitives : Primitives}
    {code : Code .impure} :
    DeadEliminationRefinement primitives code code := by
  constructor
  intro joins state referenceResult sourceResult hrelated hsource
  exact ⟨sourceResult, hsource, hrelated⟩

/--
Semantic resources indexed by the liveness trace.

The trace index prevents a semantic certificate for an unrelated rewrite from
being attached to the output. Typed smart constructors below
compose retained instructions and local elimination refinements.
-/
structure DeadCodeTrace.Resources
    (primitives : Primitives)
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    (trace : DeadCodeTrace start source finish target) : Type where
  semantic :
    DeadEliminationRefinement primitives source target

/--
Liveness-trace resources produce the semantic refinement consumed by
the exported pass validator.
-/
theorem DeadCodeTrace.Resources.refinement
    {primitives : Primitives}
    {start finish : UsedLocalDecls}
    {source target : Code .impure}
    {trace : DeadCodeTrace start source finish target}
    (resources : DeadCodeTrace.Resources primitives trace) :
    DeadEliminationRefinement primitives source target :=
  resources.semantic

namespace DeadCodeTrace.Resources

/-- Compose a retained let with exact continuation trace resources. -/
def keepLet
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {decl : LetDecl .impure}
    {sourceNext targetNext : Code .impure}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hkeep :
      afterNext.contains decl.fvarId = true ∨
        deadLetValueSafeToElim decl.value = false)
    (hnext : DeadCodeTrace.Resources primitives nextTrace) :
    DeadCodeTrace.Resources primitives
      (DeadCodeTrace.keepLet nextTrace hkeep) :=
  ⟨DeadEliminationRefinement.keepLet hnext.refinement⟩

/-- Compose a retained object-field write. -/
def keepObjectSet
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId} {index : Nat} {value : Arg .impure}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hlive : afterNext.contains objectId = true)
    (hnext : DeadCodeTrace.Resources primitives nextTrace) :
    DeadCodeTrace.Resources primitives
      (DeadCodeTrace.keepObjectSet
        (objectId := objectId) (index := index) (value := value)
        nextTrace hlive) :=
  ⟨DeadEliminationRefinement.keepObjectSet hnext.refinement⟩

/-- Compose a retained machine-word field write. -/
def keepUSizeSet
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId valueId : FVarId} {index : Nat}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hlive : afterNext.contains objectId = true)
    (hnext : DeadCodeTrace.Resources primitives nextTrace) :
    DeadCodeTrace.Resources primitives
      (DeadCodeTrace.keepUSizeSet
        (objectId := objectId) (index := index) (valueId := valueId)
        nextTrace hlive) :=
  ⟨DeadEliminationRefinement.keepUSizeSet hnext.refinement⟩

/-- Compose a retained scalar-byte field write. -/
def keepScalarSet
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId valueId : FVarId}
    {index offset : Nat} {type : Expr}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hlive : afterNext.contains objectId = true)
    (hnext : DeadCodeTrace.Resources primitives nextTrace) :
    DeadCodeTrace.Resources primitives
      (DeadCodeTrace.keepScalarSet
        (objectId := objectId) (index := index) (offset := offset)
        (valueId := valueId) (type := type) nextTrace hlive) :=
  ⟨DeadEliminationRefinement.keepScalarSet hnext.refinement⟩

/-- Compose a retained constructor-tag update. -/
def setTag
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId} {tag : Nat}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Resources primitives nextTrace) :
    DeadCodeTrace.Resources primitives
      (DeadCodeTrace.setTag
        (objectId := objectId) (tag := tag) nextTrace) :=
  ⟨DeadEliminationRefinement.keepSetTag hnext.refinement⟩

/-- Compose a retained reference-count increment. -/
def increment
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId} {count : Nat}
    {check persistent : Bool}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Resources primitives nextTrace) :
    DeadCodeTrace.Resources primitives
      (DeadCodeTrace.increment
        (objectId := objectId) (count := count)
        (check := check) (persistent := persistent) nextTrace) :=
  ⟨DeadEliminationRefinement.keepIncrement hnext.refinement⟩

/-- Compose a retained reference-count decrement. -/
def decrement
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId} {count : Nat}
    {check persistent : Bool} {objects : Option Nat}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Resources primitives nextTrace) :
    DeadCodeTrace.Resources primitives
      (DeadCodeTrace.decrement
        (objectId := objectId) (count := count)
        (check := check) (persistent := persistent)
        (objects := objects) nextTrace) :=
  ⟨DeadEliminationRefinement.keepDecrement hnext.refinement⟩

/-- Compose a retained direct deletion. -/
def delete
    {primitives : Primitives}
    {start afterNext : UsedLocalDecls}
    {sourceNext targetNext : Code .impure}
    {objectId : FVarId}
    {nextTrace :
      DeadCodeTrace start sourceNext afterNext targetNext}
    (hnext : DeadCodeTrace.Resources primitives nextTrace) :
    DeadCodeTrace.Resources primitives
      (DeadCodeTrace.delete
        (objectId := objectId) nextTrace) :=
  ⟨DeadEliminationRefinement.keepDelete hnext.refinement⟩

/-- An exact identity trace has a semantic resource certificate. -/
def reflexive
    {primitives : Primitives}
    {start finish : UsedLocalDecls}
    {code : Code .impure}
    {trace : DeadCodeTrace start code finish code} :
    DeadCodeTrace.Resources primitives trace :=
  ⟨DeadEliminationRefinement.refl⟩

end DeadCodeTrace.Resources

/-!
### Case-alternative semantic resources
-/

/-- Semantic resources for one alternative trace. -/
inductive DeadAltTrace.Resources
    (primitives : Primitives) :
    {start finish : UsedLocalDecls} →
      {source target : Alt .impure} →
      (trace : DeadAltTrace start source finish target) → Type where
  | constructor
      (hcode : DeadCodeTrace.Resources primitives codeTrace) :
      DeadAltTrace.Resources primitives
        (DeadAltTrace.constructor codeTrace)
  | default
      (hcode : DeadCodeTrace.Resources primitives codeTrace) :
      DeadAltTrace.Resources primitives
        (DeadAltTrace.default codeTrace)

/-- Pointwise semantic resources for an alternative list. -/
inductive DeadAltsTrace.Resources
    (primitives : Primitives) :
    {start finish : UsedLocalDecls} →
      {source target : List (Alt .impure)} →
      (trace : DeadAltsTrace start source finish target) → Type where
  | nil :
      DeadAltsTrace.Resources primitives DeadAltsTrace.nil
  | cons
      (hhead : DeadAltTrace.Resources primitives headTrace)
      (htail : DeadAltsTrace.Resources primitives tailTrace) :
      DeadAltsTrace.Resources primitives
        (DeadAltsTrace.cons headTrace tailTrace)

/--
A dead-local alternative trace keeps every constructor tag and the order of the arms, so a
constructor arm is missing from the target alternatives when it is missing from the source.
-/
theorem DeadAltsTrace.findCtorBody?_none
    {tag : Nat}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)} :
    DeadAltsTrace start sourceAlts finish targetAlts →
      findCtorBody? tag sourceAlts = none →
      findCtorBody? tag targetAlts = none
  | .nil, _ => rfl
  | .cons (.constructor (info := info) _) tail, hfind => by
      by_cases htag : info.cidx = tag
      · simp [findCtorBody?, htag] at hfind
      · simpa [findCtorBody?, htag] using
          DeadAltsTrace.findCtorBody?_none tail
            (by simpa [findCtorBody?, htag] using hfind)
  | .cons (.default _) tail, hfind => by
      simpa [findCtorBody?] using
        DeadAltsTrace.findCtorBody?_none tail
          (by simpa [findCtorBody?] using hfind)

namespace DeadAltsTrace.Resources

/-- Constructor selection is preserved by pointwise alternative resources. -/
theorem findCtorBody?_some
    {primitives : Primitives}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (resources : DeadAltsTrace.Resources primitives trace)
    (hfind :
      findCtorBody? tag sourceAlts = some sourceBody) :
    ∃ targetBody,
      findCtorBody? tag targetAlts = some targetBody ∧
        DeadEliminationRefinement
          primitives sourceBody targetBody := by
  cases resources with
  | nil =>
      simp [findCtorBody?] at hfind
  | cons hhead htail =>
      cases hhead with
      | @constructor info _ sourceCode _ targetCode codeTrace hcode =>
          by_cases htag : info.cidx = tag
          · have hbody : sourceCode = sourceBody := by
              simpa [findCtorBody?, htag] using hfind
            subst sourceBody
            exact
              ⟨_, by simp [findCtorBody?, htag],
                hcode.refinement⟩
          · have htailFind := by
              simpa [findCtorBody?, htag] using hfind
            obtain ⟨targetBody, htarget, hrefinement⟩ :=
              DeadAltsTrace.Resources.findCtorBody?_some
                htail htailFind
            exact
              ⟨targetBody,
                by simpa [findCtorBody?, htag] using htarget,
                hrefinement⟩
      | default hcode =>
          have htailFind := by
            simpa [findCtorBody?] using hfind
          obtain ⟨targetBody, htarget, hrefinement⟩ :=
            DeadAltsTrace.Resources.findCtorBody?_some
              htail htailFind
          exact
            ⟨targetBody,
              by simpa [findCtorBody?] using htarget,
              hrefinement⟩
termination_by sourceAlts.length

/-- Failure to find a constructor arm is preserved pointwise. -/
theorem findCtorBody?_none
    {primitives : Primitives}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (_resources : DeadAltsTrace.Resources primitives trace)
    (hfind :
      findCtorBody? tag sourceAlts = none) :
    findCtorBody? tag targetAlts = none :=
  trace.findCtorBody?_none hfind

/-- Default-arm selection is preserved by pointwise resources. -/
theorem findDefaultBody?_some
    {primitives : Primitives}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (resources : DeadAltsTrace.Resources primitives trace)
    (hfind :
      findDefaultBody? sourceAlts = some sourceBody) :
    ∃ targetBody,
      findDefaultBody? targetAlts = some targetBody ∧
        DeadEliminationRefinement
          primitives sourceBody targetBody := by
  cases resources with
  | nil =>
      simp [findDefaultBody?] at hfind
  | cons hhead htail =>
      cases hhead with
      | constructor hcode =>
          have htailFind := by
            simpa [findDefaultBody?] using hfind
          obtain ⟨targetBody, htarget, hrefinement⟩ :=
            findDefaultBody?_some htail htailFind
          exact
            ⟨targetBody,
              by simpa [findDefaultBody?] using htarget,
              hrefinement⟩
      | @default _ sourceCode _ targetCode codeTrace hcode =>
          have hbody : sourceCode = sourceBody := by
            simpa [findDefaultBody?] using hfind
          subst sourceBody
          exact
            ⟨targetCode, by simp [findDefaultBody?],
              hcode.refinement⟩
termination_by sourceAlts.length

/-- Case selection preserves the selected refinement. -/
theorem selectAlt?_some
    {primitives : Primitives}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (resources : DeadAltsTrace.Resources primitives trace)
    (hselect :
      selectAlt? tag sourceAlts = some sourceBody) :
    ∃ targetBody,
      selectAlt? tag targetAlts = some targetBody ∧
        DeadEliminationRefinement
          primitives sourceBody targetBody := by
  unfold selectAlt? at hselect ⊢
  cases hctor :
      findCtorBody? tag sourceAlts with
  | none =>
      rw [hctor] at hselect
      have htargetNone :=
        resources.findCtorBody?_none hctor
      rw [htargetNone]
      exact resources.findDefaultBody?_some hselect
  | some body =>
      rw [hctor] at hselect
      have hbody : body = sourceBody :=
        Option.some.inj hselect
      subst sourceBody
      obtain ⟨targetBody, htarget, hrefinement⟩ :=
        resources.findCtorBody?_some hctor
      rw [htarget]
      exact ⟨targetBody, rfl, hrefinement⟩

end DeadAltsTrace.Resources

/-- Pointwise alternative resources preserve a case execution. -/
theorem DeadEliminationRefinement.cases
    {primitives : Primitives}
    {start finish : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {trace : DeadAltsTrace start sourceAlts finish targetAlts}
    (resources : DeadAltsTrace.Resources primitives trace) :
    DeadEliminationRefinement primitives
      (.cases <| .mk typeName resultType discr sourceAlts.toArray)
      (.cases <| .mk typeName resultType discr targetAlts.toArray) := by
  constructor
  intro joins state referenceResult sourceResult hrelated hsource
  obtain ⟨discrValue, tag, sourceBody,
      hdiscr, htag, hselect, hbody⟩ :=
    (Exec.cases_iff
      (model primitives.withConcreteBoxing)
      joins state
      (.mk typeName resultType discr sourceAlts.toArray)
      sourceResult).mp hsource
  obtain ⟨targetBody, htargetSelect, hrefinement⟩ :=
    resources.selectAlt?_some hselect
  obtain ⟨targetResult, htargetBody, htargetRelated⟩ :=
    hrefinement.simulate hrelated hbody
  exact
    ⟨targetResult,
      (Exec.cases_iff
        (model primitives.withConcreteBoxing)
        joins state
        (.mk typeName resultType discr targetAlts.toArray)
        targetResult).mpr
          ⟨discrValue, tag, targetBody,
            hdiscr, htag, htargetSelect, htargetBody⟩,
      htargetRelated⟩

namespace DeadCodeTrace.Resources

/-- Compose a case node from pointwise alternative resources. -/
def cases
    {primitives : Primitives}
    {start afterAlts : UsedLocalDecls}
    {sourceAlts targetAlts : List (Alt .impure)}
    {altsTrace :
      DeadAltsTrace start sourceAlts afterAlts targetAlts}
    (resources : DeadAltsTrace.Resources primitives altsTrace) :
    DeadCodeTrace.Resources primitives
      (DeadCodeTrace.cases
        (typeName := typeName) (resultType := resultType)
        (discr := discr) altsTrace) :=
  ⟨DeadEliminationRefinement.cases resources⟩

end DeadCodeTrace.Resources

end Runtime

end LeanCodegen
