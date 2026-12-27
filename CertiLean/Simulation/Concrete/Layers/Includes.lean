/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.IsScalar
public import CertiLean.Simulation.Concrete.Layers

/-!
# Runtime layers included in a generic runtime

For the constructor, scalar-boxing and `lean_is_scalar` layers, `Includes
runtime` is `Runtime.Includes` at the rules of the layer: every rule of the layer,
read at the trace type of `runtime`, is an external call of `runtime`.  This lets
a step lemma take one generic `runtime` with several layers' rules instead of a
fixed stack of `extend`s.  For each layer, `call_transported` shows that its rules
read only the trace type and the empty trace, and the generic facts of
`Layers/Union.lean` give:

* `includes_extend`: `extend base` includes the layer;
* `Includes.lift`: adding further rules with `externalUnion` keeps the layer;
* `extend_eq_of_includes`: extending a runtime that already includes the
  layer gives back the same runtime, which transports a statement proved at
  `extend runtime` to `runtime`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/--
Every constructor rule, read at the trace type of `runtime`, is an external
call of `runtime`.
-/
def Includes
    (runtime : Runtime.Interface)
    (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) : Prop :=
  Runtime.Includes (ConstructorRuntimeLayer.Call · program ids) runtime

/-- A constructor rule read at `externalUnion runtime added` is one read at `runtime`. -/
theorem call_transported
    (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) :
    Runtime.Transported (ConstructorRuntimeLayer.Call · program ids) := by
  intro runtime added external arguments memory trace result finalMemory call
  cases call with
  | allocation tagFit objectFieldsFit scalarBytesFit external_eq
      arguments_eq trace_eq result_eq transition =>
      exact
        .allocation tagFit objectFieldsFit scalarBytesFit external_eq
          arguments_eq trace_eq result_eq transition
  | setter indexFit external_eq arguments_eq trace_eq result_eq
      assignment =>
      exact
        .setter indexFit external_eq arguments_eq trace_eq result_eq
          assignment

/-- The extended interface includes the constructor rules. -/
theorem includes_extend
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) :
    ConstructorRuntimeLayer.Includes (ConstructorRuntimeLayer.extend base program ids) program
      ids :=
  includes_externalUnion (call_transported program ids) base

/-- Adding further rules to a runtime keeps the constructor rules. -/
theorem Includes.lift
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers}
    (includes : ConstructorRuntimeLayer.Includes runtime program ids)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    ConstructorRuntimeLayer.Includes (externalUnion runtime added) program ids :=
  Runtime.Includes.lift (call_transported program ids) includes added

/--
Extending a runtime that already includes the constructor rules gives back
the same runtime.
-/
theorem extend_eq_of_includes
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers}
    (includes : ConstructorRuntimeLayer.Includes runtime program ids) :
    ConstructorRuntimeLayer.extend runtime program ids = runtime :=
  Runtime.Includes.externalUnion_eq (rules := (ConstructorRuntimeLayer.Call · program ids))
    includes

end CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer

namespace CertiLean.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/--
Every specialized-boxing rule, read at the trace type of `runtime`, is an
external call of `runtime`.
-/
def Includes (runtime : Runtime.Interface) : Prop :=
  Runtime.Includes ScalarBoxingRuntimeLayer.Call runtime

/-- A specialized-boxing rule read at `externalUnion runtime added` is one read at
`runtime`. -/
theorem call_transported :
    Runtime.Transported ScalarBoxingRuntimeLayer.Call := by
  intro runtime added external arguments memory trace result finalMemory call
  cases call with
  | uint32 external_eq arguments_eq trace_eq result_eq finalMemory_eq =>
      exact .uint32 external_eq arguments_eq trace_eq result_eq finalMemory_eq
  | allocating external_eq arguments_eq trace_eq result_eq transition =>
      exact .allocating external_eq arguments_eq trace_eq result_eq transition

/-- The extended interface includes the specialized-boxing rules. -/
theorem includes_extend (base : Runtime.Interface) :
    ScalarBoxingRuntimeLayer.Includes (ScalarBoxingRuntimeLayer.extend base) :=
  includes_externalUnion call_transported base

/-- Adding further rules to a runtime keeps the specialized-boxing rules. -/
theorem Includes.lift
    {runtime : Runtime.Interface}
    (includes : ScalarBoxingRuntimeLayer.Includes runtime)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    ScalarBoxingRuntimeLayer.Includes (externalUnion runtime added) :=
  Runtime.Includes.lift call_transported includes added

/--
Extending a runtime that already includes the specialized-boxing rules gives
back the same runtime.
-/
theorem extend_eq_of_includes
    {runtime : Runtime.Interface}
    (includes : ScalarBoxingRuntimeLayer.Includes runtime) :
    ScalarBoxingRuntimeLayer.extend runtime = runtime :=
  Runtime.Includes.externalUnion_eq (rules := ScalarBoxingRuntimeLayer.Call) includes

end CertiLean.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer

namespace CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/--
Every helper transition, read at the trace type of `runtime`, is an external
call of `runtime`.
-/
def Includes (runtime : Runtime.Interface) : Prop :=
  Runtime.Includes IsScalarRuntimeLayer.Call runtime

/-- A helper transition read at `externalUnion runtime added` is one read at `runtime`. -/
theorem call_transported :
    Runtime.Transported IsScalarRuntimeLayer.Call := by
  intro runtime added external arguments memory trace result finalMemory call
  cases call with
  | tagged odd => exact .tagged odd
  | heap even => exact .heap even

/-- The extended interface includes the helper transitions. -/
theorem includes_extend (base : Runtime.Interface) :
    IsScalarRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base) :=
  includes_externalUnion call_transported base

/-- Adding further rules to a runtime keeps the helper transitions. -/
theorem Includes.lift
    {runtime : Runtime.Interface}
    (includes : IsScalarRuntimeLayer.Includes runtime)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    IsScalarRuntimeLayer.Includes (externalUnion runtime added) :=
  Runtime.Includes.lift call_transported includes added

/--
Extending a runtime that already includes the helper transitions gives back
the same runtime.
-/
theorem extend_eq_of_includes
    {runtime : Runtime.Interface}
    (includes : IsScalarRuntimeLayer.Includes runtime) :
    IsScalarRuntimeLayer.extend runtime = runtime :=
  Runtime.Includes.externalUnion_eq (rules := IsScalarRuntimeLayer.Call) includes

end CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer
