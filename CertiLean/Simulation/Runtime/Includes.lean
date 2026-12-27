/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.GeneratedRuntime

/-!
# The generated runtime over the generated runtime

Every rule of the closure layer (`lean_alloc_closure`, `lean_closure_set`) and of the five data
layers (`DataRuntimeIncludes`: `lean_alloc_ctor`, `lean_ctor_set`, the scalar boxings,
`lean_is_scalar`, the scalar setters, the reference-count calls and `lean_del_object`) is an
external call of the generated runtime over every `base`, so stacking the layers again adds no
call:

* `ClosureRuntimeLayer.includes_generatedRuntime`: every closure rule is a call of
  `GeneratedRuntime base program ids` (the data rules: `DataRuntimeIncludes.dataRuntime`);
* `GeneratedRuntime.eq_of_includes`: the generated runtime over a runtime that has every closure
  rule (`ClosureRuntimeLayer.Includes`) and every data rule (`DataRuntimeIncludes`) as a call is
  that runtime, each data layer by its `extend_eq_of_includes` and the closure layer by
  `externalUnion_eq_of_included`; at `GeneratedRuntime base program ids`,
  `GeneratedRuntime (GeneratedRuntime base program ids) program ids = GeneratedRuntime base program
  ids`.

The helper contracts of the generated runtime are `GeneratedRuntime.IncludesOn E runtime program
ids` (EndToEnd/Runtime/IncludesOn.lean), at every external function for `E = fun _ => True`; the
generated runtime over every `base` meets them at every `E` (`IncludesOn.generatedRuntime`, from
`eq_of_includes`).

Proof scope: facts of the runtime model, no claim about a source function.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- Every closure rule (`lean_alloc_closure`, `lean_closure_set`) of the closure layer over
`GeneratedRuntime base program ids` is a call of `GeneratedRuntime base program ids`: the closure
layer over `base` has it (`includes_extend`), and each data layer above keeps it (`lift`). For every
base, program and identifier set. -/
theorem ClosureRuntimeLayer.includes_generatedRuntime (base : Runtime.Interface)
    (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) :
    ClosureRuntimeLayer.Includes (GeneratedRuntime base program ids) := by
  let closureRuntime := ClosureRuntimeLayer.extend base
  let constructorRuntime := ConstructorRuntimeLayer.extend closureRuntime program ids
  let boxingRuntime := ScalarBoxingRuntimeLayer.extend constructorRuntime
  let isScalarRuntime := IsScalarRuntimeLayer.extend boxingRuntime
  let scalarSetRuntime := ScalarSetRuntimeLayer.extend isScalarRuntime program
  exact
    (((((ClosureRuntimeLayer.includes_extend base).lift
      (ConstructorRuntimeLayer.Call closureRuntime program ids)).lift
      (ScalarBoxingRuntimeLayer.Call constructorRuntime)).lift
      (IsScalarRuntimeLayer.Call boxingRuntime)).lift
      (ScalarSetRuntimeLayer.Call isScalarRuntime program)).lift
      (RefCountRuntimeLayer.Call scalarSetRuntime)

namespace GeneratedRuntime

/-- **The generated runtime over a runtime that has the closure and data rules as calls is that
runtime.** Every layer of `GeneratedRuntime runtime program ids` adds only calls of `runtime`
(`extend_eq_of_includes` of each data layer, `externalUnion_eq_of_included` for the closure layer).
For every runtime, program and identifier set; `runtime = GeneratedRuntime base program ids` has
both premises (`ClosureRuntimeLayer.includes_generatedRuntime`, `DataRuntimeIncludes.dataRuntime`). -/
theorem eq_of_includes {runtime : Runtime.Interface} {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} (closureIncludes : ClosureRuntimeLayer.Includes runtime)
    (data : DataRuntimeIncludes runtime program ids) :
    GeneratedRuntime runtime program ids = runtime := by
  have closure : ClosureRuntimeLayer.extend runtime = runtime :=
    externalUnion_eq_of_included (added := ClosureRuntimeLayer.Call runtime) closureIncludes.call
  simp only [GeneratedRuntime, DataRuntime, closure,
    ConstructorRuntimeLayer.extend_eq_of_includes data.constructor,
    ScalarBoxingRuntimeLayer.extend_eq_of_includes data.scalarBoxing,
    IsScalarRuntimeLayer.extend_eq_of_includes data.isScalar,
    ScalarSetRuntimeLayer.extend_eq_of_includes data.scalarSet,
    RefCountRuntimeLayer.extend_eq_of_includes data.refCount]

end GeneratedRuntime

end CertiLean.CompCert.V318.Concrete.Runtime
