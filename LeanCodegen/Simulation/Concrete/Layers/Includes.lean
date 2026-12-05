/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.IsScalar
import LeanCodegen.Simulation.Concrete.Layers

/-!
# Runtime layers included in a generic runtime

For the constructor, scalar-boxing and `lean_is_scalar` layers, `Includes
runtime` states that every rule of the layer, read at the trace type of
`runtime`, is an external call of `runtime`.  This lets a step lemma take one
generic `runtime` with several layers' rules instead of a fixed stack of
`extend`s.  For each layer:

* `includes_extend`: `extend base` includes the layer;
* `Includes.lift`: adding further rules with `externalUnion` keeps the layer;
* `extend_eq_of_includes`: extending a runtime that already includes the
  layer gives back the same runtime, which transports a statement proved at
  `extend runtime` to `runtime`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
Every constructor rule, read at the trace type of `runtime`, is an external
call of `runtime`.
-/
structure Includes
    (runtime : Runtime.Interface)
    (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) : Prop where
  call :
    ∀ {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory : Memory.State}
      {trace : runtime.Trace}
      {result : Value}
      {finalMemory : Memory.State},
      Call runtime program ids external arguments memory trace result
          finalMemory →
        runtime.externalCall external arguments memory trace result finalMemory

/-- The extended interface includes the constructor rules. -/
theorem includes_extend
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) :
    Includes (extend base program ids) program ids := by
  constructor
  intro external arguments memory trace result finalMemory call
  cases call with
  | allocation tagFit objectFieldsFit scalarBytesFit external_eq
      arguments_eq trace_eq result_eq transition =>
      exact
        Or.inr
          (.allocation tagFit objectFieldsFit scalarBytesFit external_eq
            arguments_eq trace_eq result_eq transition)
  | setter indexFit external_eq arguments_eq trace_eq result_eq
      assignment =>
      exact
        Or.inr
          (.setter indexFit external_eq arguments_eq trace_eq result_eq
            assignment)

/-- Adding further rules to a runtime keeps the constructor rules. -/
theorem Includes.lift
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers}
    (includes : Includes runtime program ids)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    Includes (externalUnion runtime added) program ids := by
  constructor
  intro external arguments memory trace result finalMemory call
  cases call with
  | allocation tagFit objectFieldsFit scalarBytesFit external_eq
      arguments_eq trace_eq result_eq transition =>
      exact
        Or.inl
          (includes.call
            (.allocation tagFit objectFieldsFit scalarBytesFit external_eq
              arguments_eq trace_eq result_eq transition))
  | setter indexFit external_eq arguments_eq trace_eq result_eq
      assignment =>
      exact
        Or.inl
          (includes.call
            (.setter indexFit external_eq arguments_eq trace_eq result_eq
              assignment))

/--
Extending a runtime that already includes the constructor rules gives back
the same runtime.
-/
theorem extend_eq_of_includes
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers}
    (includes : Includes runtime program ids) :
    extend runtime program ids = runtime :=
  externalUnion_eq_of_included (added := Call runtime program ids) includes.call

end LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
Every specialized-boxing rule, read at the trace type of `runtime`, is an
external call of `runtime`.
-/
structure Includes (runtime : Runtime.Interface) : Prop where
  call :
    ∀ {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory : Memory.State}
      {trace : runtime.Trace}
      {result : Value}
      {finalMemory : Memory.State},
      Call runtime external arguments memory trace result finalMemory →
        runtime.externalCall external arguments memory trace result finalMemory

/-- The extended interface includes the specialized-boxing rules. -/
theorem includes_extend (base : Runtime.Interface) :
    Includes (extend base) := by
  constructor
  intro external arguments memory trace result finalMemory call
  cases call with
  | uint32 external_eq arguments_eq trace_eq result_eq finalMemory_eq =>
      exact
        Or.inr
          (.uint32 external_eq arguments_eq trace_eq result_eq
            finalMemory_eq)
  | allocating external_eq arguments_eq trace_eq result_eq transition =>
      exact
        Or.inr
          (.allocating external_eq arguments_eq trace_eq result_eq
            transition)

/-- Adding further rules to a runtime keeps the specialized-boxing rules. -/
theorem Includes.lift
    {runtime : Runtime.Interface}
    (includes : Includes runtime)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    Includes (externalUnion runtime added) := by
  constructor
  intro external arguments memory trace result finalMemory call
  cases call with
  | uint32 external_eq arguments_eq trace_eq result_eq finalMemory_eq =>
      exact
        Or.inl
          (includes.call
            (.uint32 external_eq arguments_eq trace_eq result_eq
              finalMemory_eq))
  | allocating external_eq arguments_eq trace_eq result_eq transition =>
      exact
        Or.inl
          (includes.call
            (.allocating external_eq arguments_eq trace_eq result_eq
              transition))

/--
Extending a runtime that already includes the specialized-boxing rules gives
back the same runtime.
-/
theorem extend_eq_of_includes
    {runtime : Runtime.Interface}
    (includes : Includes runtime) :
    extend runtime = runtime :=
  externalUnion_eq_of_included (added := Call runtime) includes.call

end LeanCodegen.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
Every helper transition, read at the trace type of `runtime`, is an external
call of `runtime`.
-/
structure Includes (runtime : Runtime.Interface) : Prop where
  call :
    ∀ {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory : Memory.State}
      {trace : runtime.Trace}
      {result : Value}
      {finalMemory : Memory.State},
      Call runtime external arguments memory trace result finalMemory →
        runtime.externalCall external arguments memory trace result finalMemory

/-- The extended interface includes the helper transitions. -/
theorem includes_extend (base : Runtime.Interface) :
    Includes (extend base) := by
  constructor
  intro external arguments memory trace result finalMemory call
  cases call with
  | tagged odd => exact Or.inr (.tagged odd)
  | heap even => exact Or.inr (.heap even)

/-- Adding further rules to a runtime keeps the helper transitions. -/
theorem Includes.lift
    {runtime : Runtime.Interface}
    (includes : Includes runtime)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    Includes (externalUnion runtime added) := by
  constructor
  intro external arguments memory trace result finalMemory call
  cases call with
  | tagged odd => exact Or.inl (includes.call (.tagged odd))
  | heap even => exact Or.inl (includes.call (.heap even))

/--
Extending a runtime that already includes the helper transitions gives back
the same runtime.
-/
theorem extend_eq_of_includes
    {runtime : Runtime.Interface}
    (includes : Includes runtime) :
    extend runtime = runtime :=
  externalUnion_eq_of_included (added := Call runtime) includes.call

end LeanCodegen.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer
