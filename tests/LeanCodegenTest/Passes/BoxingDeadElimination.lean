/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.Boxing.Pass

/-!
# The dead-elimination stage of explicit boxing through its certificate

The predicate `ExplicitDeadEliminationRefinement` is retired: its one field `simulate` is the
statement of `ExplicitDeadEliminationCertificate.simulate`. `RetiredDeadEliminationRefinement`
below is that predicate, unchanged; the `example` shows that every certificate of the
`elimDeadVars` stage gives it, at every join environment and state.
-/

namespace LeanCodegenTest.Passes.BoxingDeadElimination

open Lean
open Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.Runtime

/-- The retired `ExplicitDeadEliminationRefinement`, unchanged: the `elimDeadVars` stage from
`source` to `target` keeps every result related to a reference result by
`ExplicitExecResultsRelated`. -/
structure RetiredDeadEliminationRefinement
    (primitives : Primitives)
    (joins : JoinEnv) (state : State)
    (source target : Code .impure) : Prop where
  simulate :
    ∀ {referenceResult sourceResult :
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

/-- A certificate of the `elimDeadVars` stage gives the retired predicate. -/
example {primitives : Primitives} {source target : Code .impure}
    (certificate : ExplicitDeadEliminationCertificate primitives source target)
    (joins : JoinEnv) (state : State) :
    RetiredDeadEliminationRefinement primitives joins state source target :=
  ⟨certificate.simulate⟩

end LeanCodegenTest.Passes.BoxingDeadElimination
