/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLeanExamples.FlipLoop.Placement
public import CertiLean.EndToEnd.HeaderHelpers
public import CertiLeanExamples.FlipLoop.Placement
public import CertiLean.Simulation.Concrete.SelfTail.Framed

/-!
# The located body of `flipLoop`

`bodyRecursive` composes the located recursive simulation of `flipLoop`'s body from the steps of its
nodes: the scalar two-constructor `cases` on `b` (`LocatedRecursiveWith.scalarTwoConstructor`),
whose `false` arm returns `x` (`LocatedRecursiveWith.returnLocal`) and whose `true` arm binds the
literal `_x.3 := 0` (`LocatedRecursiveWith.scalarLet`) and makes the self tail call `site`
(`LocatedRecursiveWith.selfTailLet`).

The step of the self tail call takes the hypothesis `restart` of `selfTailLet`, the
`SelfTailRestart` of `site` at the root frame `none`: after the assignment `b = _x.3`, the body
at `_start` runs from the rebound frame to a state related to the result of the source call of
`flipLoop`.

At the root frame `⟨reserved, rootMemory, declaration.type⟩`, `bodyRecursive` is the framed body
(`FramedLocatedRecursive`), whose returned local `x` is ready at `flipLoop`'s result type
(`x_returnReady`).
-/

@[expose] public section

namespace CertiLean.EndToEnd.FlipLoop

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

/-- The two-way `if` of `flipLoop`'s body compares the byte tag of `b` with the literal tags of
`Bool` in the LP64 target of `certified`. -/
certilean_certificate compatibility

certilean_certificate localType (name := b_localType)
    (fvar := uniqFVarId 1) (type := ImpureType.uint8)

/-- The returned local `x` has the generated representation `uint8_t` of `flipLoop`'s result
type. -/
theorem x_returnReady : ReturnTypeReadiness.ReturnReady directContext declaration.type
    (uniqFVarId 2) :=
  ⟨ImpureType.uint8, .uint8, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/--
**The body of `flipLoop`**, at every root frame `frame` and root, under every continuation, and
the empty Clight tail: the `cases` on `b`, whose arms return `x` or bind `_x.3 := 0` and make the
self tail call `flipLoop _x.3 x`. `ready` is the readiness of the returned local `x` at the root
frame (`x_returnReady` at `declaration.type`). `restart` is the `SelfTailRestart` of `site` at
`frame`: after the jump arguments assign `b`, the body at `_start` runs to a state related to the
result of the source call. At the root frame `⟨reserved, rootMemory, declaration.type⟩`, every
return state of the simulation preserves the `reserved` blocks of `rootMemory` and every returned
value has the generated type of `flipLoop`'s result type.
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
    {frame : Option RootFrame}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {root : Option LexicalRoot}
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (ready : RootFrame.ReturnReady frame directContext (uniqFVarId 2))
    (restart :
      SelfTailRestart frame primitives projectionIds targetLocals rootAllocation
        (placement executionContinuation) site.argumentArray (uniqFVarId 4)) :
    LocatedRecursiveWith frame none checked runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult
      (RootFrame.resultRelation frame
        (ResultRelation checked runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation))
      (LoopParameters.loopCode trueArm) [] root :=
  LocatedRecursiveWith.scalarTwoConstructor compatibility b_localType
    (by
      intro alternative member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> kernel_rfl)
    (by
      intro alternative member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact LocatedRecursiveWith.returnLocal (fvarId := uniqFVarId 2) ready
      · obtain ⟨header⟩ := lp64BoxHeader
        exact
          LocatedRecursiveWith.scalarLet (certified := programCertificate)
            (functionDeclaration := declaration) ⟨rfl⟩ literalRefinement rfl
            (.uint8 0) trivial
            (LocatedRecursiveWith.selfTailLet
              (programEnvironment runtime executionContinuation) header site
              (placement executionContinuation) rfl restart))

end

end CertiLean.EndToEnd.FlipLoop
