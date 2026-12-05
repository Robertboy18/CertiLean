/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Clight

/-!
# The `UInt32` forms of the source-to-Clight return theorems

`returning_of_resultRelation`, `returns_of_execution` and `returns_of_source`
(`LeanCodegen/Source/Clight.lean`) hold for every returned `Runtime.Scalar`, with the Clight value
`EndToEnd.scalarValue` of the scalar. Each `example` below is the statement of the retired
`UInt32` form of one of them, copied with its binders and conclusion, proved by the general
theorem: the Clight value of `.uint32 v` is `.int v`.
-/

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

namespace LeanCodegen.Source

/-- The `UInt32` form of `returning_of_resultRelation`: a returned `UInt32` scalar is related only
to a Clight return of the same integer to the return continuation of the relation. -/
example {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {returnContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {v : UInt32} {s₁ : LeanCodegen.Runtime.State}
    {target : ClightSemantics.State (clightModel program runtime)}
    (h : ResultRelation program runtime primitives projectionIds
      returnContinuation targetLocals
      rootAllocation (.returned (.scalar (.uint32 v)) s₁) target) :
    ∃ m, target = .returning (.int v) returnContinuation m :=
  returning_of_resultRelation h

/-- The `UInt32` form of `returns_of_execution`, at a returned `UInt32` scalar `v`. -/
example {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {returnContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {entry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {call : ClightSemantics.State (clightModel program runtime)}
    {s₀ : LeanCodegen.Runtime.State} {body : Code .impure} {v : UInt32}
    (source : ∃ r s₁, Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty s₀ body
      (.returned r s₁) ∧ r = .scalar (.uint32 v))
    (execution : ∀ {res : ExecResult (LeanCodegen.Runtime.model primitives)},
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty s₀ body res →
      ∃ entryLocals rootAllocation traces target,
        ClightSemantics.Steps (clightModel program runtime) entry call traces target ∧
        ResultRelation program runtime primitives projectionIds
          returnContinuation entryLocals
          rootAllocation res target) :
    ∃ traces m,
      ClightSemantics.Steps (clightModel program runtime) entry call traces
        (.returning (.int v) returnContinuation m) :=
  returns_of_execution source execution

/-- The `UInt32` form of `returns_of_source`, at a returned `UInt32` scalar `v`. -/
example {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {returnContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {entry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {call : ClightSemantics.State (clightModel program runtime)}
    {s₀ : LeanCodegen.Runtime.State} {body : Code .impure} {v : UInt32}
    (source : ∃ r s₁, Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty s₀ body
      (.returned r s₁) ∧ r = .scalar (.uint32 v))
    (execution : ∀ (projectionIds : ProjectionHeaderClight.Identifiers)
      {res : ExecResult (LeanCodegen.Runtime.model primitives)},
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty s₀ body res →
      ∃ entryLocals rootAllocation traces target,
        ClightSemantics.Steps (clightModel program runtime) entry call traces target ∧
        ResultRelation program runtime primitives projectionIds
          returnContinuation entryLocals
          rootAllocation res target) :
    ∃ traces m,
      ClightSemantics.Steps (clightModel program runtime) entry call traces
        (.returning (.int v) returnContinuation m) :=
  returns_of_source source execution

end LeanCodegen.Source
