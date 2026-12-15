/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Body.RefCount
import CertiLean.Simulation.Concrete.Body.Callee
import CertiLean.Tactic.Axioms

/-!
# The framed simulation of a body at a nonempty table of statics

`CalleeBodyReadyAt.framedLocatedRecursive` takes the certificate of a body at a table `pointers`
of statics and, with the table placed at the root (`StaticValues.Placed`: the global of each entry
holds the word related to its source value, a tagged scalar or a heap address) and every call of
an entry of the table reading its value, gives the framed simulation of the body: its
`groundRead` case is `LocatedRecursiveWith.groundReadLet`. The example below applies it to the
certificate that one kernel evaluation of the validator gives at the one-entry table of `closed`
(`RefCount.leafIncReadyAtStatics`).
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd.CallChain
open CertiLeanTest.Body.RefCount (leafIncCode leafIncReadyAtStatics)

namespace CertiLeanTest.Certify.GroundFramed

/-- The table of ground statics of `leafIncReadyAtStatics`: `closed` with the identifier of
`lp_closed`. -/
abbrev closedPointers : List (Name × Clight.Ident) :=
  [(`closed, LP64ClightContext.sourceIdentifier "lp_closed")]

/-- The certificate of `leafIncCode true` at the table `closedPointers`, which the validator gives,
has the framed simulation in `(leafCallee runtime).lowered` over the primitives with calls `R`,
for every source value of `closed`, a tagged scalar or a heap address, at which the table is
placed at the root and that the calls of `closed` read. -/
theorem leafInc_framedLocatedRecursive {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine checked runtime projectionIds P functions R)
    (entries : CallsRefineEntries checked runtime projectionIds P functions R)
    {returnType : Expr}
    (returnsReady :
      ReturnTypeReadiness.CodeReady (leafCallee runtime).directContext returnType
        (leafIncCode true))
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {value : SourceValue}
    (placed :
      (StaticValues.mk closedPointers fun _ => value).Placed checked.input reserved rootAllocation
        rootMemory)
    (reads :
      ∀ {arguments state finalState result}, R `closed arguments state finalState result →
        finalState = state ∧ result = value) :
    FramedLocatedRecursive checked runtime { primitives with call := R } projectionIds
      (leafCallee runtime).directContext (leafCallee runtime).lowered functionContinuation
      executionContinuation targetLocals rootAllocation reserved rootMemory returnType sourceJoins
      sourceResult (leafIncCode true) :=
  (leafIncReadyAtStatics boxing constructor boxingRefinement littleEndian
      (P := P) (functions := functions)).framedLocatedRecursive
    checked_input rfl closed refined (fun _ _ => entries) returnsReady
    (placed.placedAt fun entry member info required => by
      simp only [List.mem_singleton] at member
      subst member
      have object :
          (match Direct.requireFunction leafContext `closed with
            | .ok info => Direct.isObjectType info.signature.type
            | .error _ => true) = true := by
        decide +kernel
      change Direct.requireFunction leafContext `closed = .ok info at required
      rw [required] at object
      exact object)
    fun entry member => by
      simp only [List.mem_singleton] at member
      subst member
      exact reads

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms leafInc_framedLocatedRecursive

end CertiLeanTest.Certify.GroundFramed
