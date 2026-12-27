/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.SelfTail.BufferedLet
public import CertiLean.Simulation.Concrete.SelfTail.Callee

/-!
# The buffered self tail call of a generated function

`JoinedCallee.selfTailBufferedLetWith` is the located step of a buffered self tail call
(`LocatedRecursiveWith.selfTailBufferedLetWith`) of a generated function `callee` at every root
frame, invariant, list of entry premises and result relation: the placement of the step is the
callee's own placement, so the step needs only the buffered self tail site
(`SelfTailBufferedSite`) and the restart of the call at `_start` (`SelfTailRestartWith`).
`JoinedCallee.selfTailBufferedFramed` is its framed form, from the restarts of the self tail
calls (`SelfTailRestart`) at every continuation.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
**The located step of a buffered self tail call of a generated function, at every root frame,
invariant, list of entry premises and result relation.** A buffered self tail call `site` of the
generated function `callee`, the `let` of `declaration` before `next`, has a located simulation
(`LocatedRecursiveWith`) at the root frame `frame`, the invariant `invariant`, the entry premises
`entryPremises` and the result relation `resultRelation`, followed by any Clight tail, at every
root and function continuation, when the call restarts at `_start` of the placement of `callee`
under `executionContinuation` at that frame, those entry premises and that result relation
(`restart`, `SelfTailRestartWith`).
-/
theorem JoinedCallee.selfTailBufferedLetWith
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    (callee : JoinedCallee program runtime)
    {declaration : LetDecl .impure} {next : Code .impure}
    (site : SelfTailBufferedSite callee.directContext declaration next)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {frame : Option RootFrame} {invariant : Option (CertiLean.Runtime.State → Prop)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {entryPremises :
      List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (restart :
      SelfTailRestartWith frame primitives projectionIds targetLocals rootAllocation
        (callee.placement.rebaseContinuation executionContinuation) site.argumentArray
        declaration.fvarId entryPremises resultRelation) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail
      root entryPremises :=
  LocatedRecursiveWith.selfTailBufferedLetWith site
    (callee.placement.rebaseContinuation executionContinuation)
    (callee.placement.emittedLabelLayout callee.context_eq callee.functionInfo callee.active
      callee.value callee.functionEmission .one).1
    restart

/--
**The framed step of a buffered self tail call of a generated function**:
`selfTailBufferedLetWith` at the root frame `⟨reserved, rootMemory, returnType⟩`, no invariant and
no entry premise. A buffered self tail call `site` of `callee` has a framed located simulation
(`FramedLocatedRecursive`) at that frame, at every function and execution continuation, when every
self tail call restarts at `_start` at that frame at every continuation (`restarts`).
-/
theorem JoinedCallee.selfTailBufferedFramed
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    (callee : JoinedCallee program runtime)
    {declaration : LetDecl .impure} {next : Code .impure}
    (site : SelfTailBufferedSite callee.directContext declaration next)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (restarts :
      ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
        argumentArray resultId,
        SelfTailRestart (some ⟨reserved, rootMemory, returnType⟩) primitives projectionIds
          targetLocals rootAllocation (callee.placement.rebaseContinuation continuation)
          argumentArray resultId) :
    FramedLocatedRecursive program runtime primitives projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult (.let declaration next) :=
  JoinedCallee.selfTailBufferedLetWith callee site (restarts _ _ _)

end CertiLean.CompCert.V318.Concrete.Runtime
