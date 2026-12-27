/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Recursive

/-!
# A trivial further entry premise

`LocatedRecursiveWith.withTrue_iff`: for every code, frame, result relation and pair of entry
premises `first` and `second`, a located simulation under the entry premises
`[first, second, fun _ _ _ => True]` is one under `[first, second]`, and back. A lemma stated
under a third entry premise `extra` thus gives the lemma under two at `extra := fun _ _ _ => True`.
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

namespace LocatedRecursiveWith

variable
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}

/-- The trivial entry premise adds nothing: a located simulation under the entry premises
`[first, second, fun _ _ _ => True]` is one under `[first, second]` (the third premise holds on
every entry), and back (`append_entryPremises`). -/
theorem withTrue_iff {first second : BlockAllocation → Runtime.State → Memory.State → Prop} :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root [first, second, fun _ _ _ => True] ↔
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code clightTail root [first, second] := by
  refine ⟨fun recursive => ?_, append_entryPremises [fun _ _ _ => True]⟩
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · intro _ _ _ _ _ located heldFirst heldSecond
    exact recursive located heldFirst heldSecond trivial
  · intro valid avoids below unreserved _ _ _ _ _ located heldFirst heldSecond
    exact recursive valid avoids below unreserved located heldFirst heldSecond trivial

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
