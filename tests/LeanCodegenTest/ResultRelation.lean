/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.ScalarRecursive

/-!
# Tests for the return continuation of the result relations

`ResultRelation`, `ScalarResultRelation` and the generic
`RuntimeRefinement.ResultRelation` take the expected return
continuation. A returned source result is not related to a Clight `returning`
state whose continuation is a different one, here `.stop` against the switch
frame `.switch .stop`.
-/

namespace LeanCodegen.SimulationTests.ResultRelation

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

/-- At the return continuation `.stop`, a return to `.switch .stop` is not related. -/
example
    {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceValue : LeanCodegen.Runtime.Value}
    {sourceState : LeanCodegen.Runtime.State}
    {targetValue : Value}
    {finalMemory : Memory.State} :
    ¬ ResultRelation program runtime primitives projectionIds
        .stop targetLocals rootAllocation (.returned sourceValue sourceState)
        (.returning targetValue (.switch .stop) finalMemory) :=
  by
    intro related
    obtain ⟨continuation_eq, -⟩ := related
    exact nomatch continuation_eq

/-- The same exclusion for `ScalarResultRelation`. -/
example
    {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceValue : LeanCodegen.Runtime.Value}
    {sourceState : LeanCodegen.Runtime.State}
    {targetValue : Value}
    {finalMemory : Memory.State} :
    ¬ ScalarResultRelation program runtime primitives projectionIds
        .stop targetLocals rootAllocation (.returned sourceValue sourceState)
        (.returning targetValue (.switch .stop) finalMemory) :=
  by
    intro related
    obtain ⟨continuation_eq, -⟩ := related
    exact nomatch continuation_eq

/-- At any return continuation, a return to a different continuation is not related. -/
example
    {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {returnContinuation other :
      ClightSemantics.Continuation (clightModel program runtime)}
    (different : other ≠ returnContinuation)
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceValue : LeanCodegen.Runtime.Value}
    {sourceState : LeanCodegen.Runtime.State}
    {targetValue : Value}
    {finalMemory : Memory.State} :
    ¬ ResultRelation program runtime primitives projectionIds
        returnContinuation targetLocals rootAllocation
        (.returned sourceValue sourceState)
        (.returning targetValue other finalMemory) :=
  by
    intro related
    obtain ⟨continuation_eq, -⟩ := related
    exact different continuation_eq

/--
For the generic refinement, a return to `.switch .stop` is not
related at the return continuation `.stop`.
-/
example
    {primitives : LeanCodegen.Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      Simulation.RuntimeRefinement primitives model clightContext)
    {sourceValue : LeanCodegen.Runtime.Value}
    {sourceState : LeanCodegen.Runtime.State}
    {targetValue : model.Value}
    {finalMemory : model.Memory} :
    ¬ refinement.ResultRelation .stop (.returned sourceValue sourceState)
        (.returning targetValue (.switch .stop) finalMemory) :=
  by
    intro related
    obtain ⟨continuation_eq, -⟩ := related
    exact nomatch continuation_eq

end LeanCodegen.SimulationTests.ResultRelation
