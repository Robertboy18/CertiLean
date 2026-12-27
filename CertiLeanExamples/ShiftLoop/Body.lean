/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLeanExamples.ShiftLoop.Placement
public import CertiLean.EndToEnd.HeaderHelpers
public import CertiLeanExamples.ShiftLoop.Placement
public import CertiLean.Simulation.Concrete.Cases.If

/-!
# The located body of `shiftLoop`

`bodyRecursive` composes the located recursive simulation of `shiftLoop`'s body from the steps of
its nodes: the scalar two-constructor `cases` on `b` (`LocatedRecursiveWith.scalarTwoConstructor`),
whose `false` arm returns `x` (`LocatedRecursiveWith.returnLocal`) and whose `true` arm binds the
literal `_x.4 := 0` (`LocatedRecursiveWith.scalarLet`) and makes the self tail call `site`
(`LocatedRecursiveWith.selfTailLet`).

The step of the self tail call takes the hypothesis `restart` of `selfTailLet`, the
`SelfTailRestart` of `site` at the root frame `none`: after the assignments `b = _x.4` and
`x = y`, the body at `_start` runs from the rebound frame to a state related to the result of the
source call of `shiftLoop`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-- The two-way `if` of `shiftLoop`'s body compares the byte tag of `b` with the literal tags of
`Bool` in the LP64 target of `programCertificate`. -/
certilean_certificate compatibility

certilean_certificate localType (name := b_localType)
    (fvar := uniqFVarId 1) (type := ImpureType.uint8)

/--
**The body of `shiftLoop`**, at every root, under every continuation, and the empty Clight tail:
the `cases` on `b`, whose arms return `x` or bind `_x.4 := 0` and make the self tail call
`shiftLoop _x.4 y y`. `restart` is the `SelfTailRestart` of `site`: after the jump arguments
assign `b` and `x`, the body at `_start` runs to a state related to the result of the source
call.
-/
theorem bodyRecursive
    {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {root : Option LexicalRoot}
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (restart :
      SelfTailRestart none primitives projectionIds targetLocals rootAllocation
        (placement executionContinuation) site.argumentArray (uniqFVarId 5)) :
    LocatedRecursive checked runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (LoopParameters.loopCode trueArm) [] root :=
  LocatedRecursiveWith.scalarTwoConstructor (frame := none) (invariant := none)
    compatibility b_localType
    (by
      intro alternative member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> kernel_rfl)
    (by
      intro alternative member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact LocatedRecursiveWith.returnLocal (frame := none) (invariant := none)
          (fvarId := uniqFVarId 2) trivial
      · obtain ⟨header⟩ := lp64BoxHeader
        exact
          LocatedRecursiveWith.scalarLet (frame := none) (invariant := none)
            (certified := programCertificate)
            (functionDeclaration := declaration) ⟨rfl⟩ literalRefinement rfl
            (.uint8 0) trivial
            (LocatedRecursiveWith.selfTailLet (frame := none) (invariant := none)
              (programEnvironment runtime executionContinuation) header site
              (placement executionContinuation) rfl restart))

end

end CertiLean.EndToEnd.ShiftLoop
