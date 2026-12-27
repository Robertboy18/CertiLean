/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Layers.Includes
public import CertiLean.Simulation.Concrete.Layers.RefCount
public import CertiLean.Simulation.Concrete.Layers.ScalarSet

/-!
# The runtime of data-carrying bodies

`DataRuntime` stacks the five runtime layers a body with constructors,
boxing, scalar tests, scalar setters and reference counting calls into:
constructor allocation and object setters, scalar boxing, `lean_is_scalar`,
the scalar and `size_t` setters, and the reference-count calls.

Step lemmas do not fix this stack.  They take a runtime `runtime` together
with `DataRuntimeIncludes runtime program ids`, which states that every rule
of each layer is an external call of `runtime`;
`DataRuntimeIncludes.dataRuntime` shows that `DataRuntime` meets it, and any
further layer added on top keeps it (`DataRuntimeIncludes.lift`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The five data runtime layers over `base`, constructors innermost. -/
abbrev DataRuntime (base : Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) : Runtime.Interface :=
  RefCountRuntimeLayer.extend
    (ScalarSetRuntimeLayer.extend
      (IsScalarRuntimeLayer.extend
        (ScalarBoxingRuntimeLayer.extend
          (ConstructorRuntimeLayer.extend base program ids)))
      program)

/-- Every rule of the five data runtime layers is an external call of `runtime`. -/
structure DataRuntimeIncludes (runtime : Runtime.Interface)
    (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) :
    Prop where
  constructor : ConstructorRuntimeLayer.Includes runtime program ids
  scalarBoxing : ScalarBoxingRuntimeLayer.Includes runtime
  isScalar : IsScalarRuntimeLayer.Includes runtime
  scalarSet : ScalarSetRuntimeLayer.Includes runtime program
  refCount : RefCountRuntimeLayer.Includes runtime

namespace DataRuntimeIncludes

/-- Adding further rules to a runtime keeps every data rule. -/
theorem lift
    {runtime : Runtime.Interface}
    {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers}
    (includes : DataRuntimeIncludes runtime program ids)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        runtime.Trace → Value → Memory.State → Prop) :
    DataRuntimeIncludes (externalUnion runtime added) program ids where
  constructor := includes.constructor.lift added
  scalarBoxing := includes.scalarBoxing.lift added
  isScalar := includes.isScalar.lift added
  scalarSet := includes.scalarSet.lift added
  refCount := includes.refCount.lift added

/-- `DataRuntime` includes every data rule. -/
theorem dataRuntime (base : Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) :
    DataRuntimeIncludes (DataRuntime base program ids) program ids := by
  let constructorRuntime := ConstructorRuntimeLayer.extend base program ids
  let boxingRuntime := ScalarBoxingRuntimeLayer.extend constructorRuntime
  let isScalarRuntime := IsScalarRuntimeLayer.extend boxingRuntime
  let scalarSetRuntime := ScalarSetRuntimeLayer.extend isScalarRuntime program
  exact {
    constructor :=
      ((((ConstructorRuntimeLayer.includes_extend base program ids).lift
        (ScalarBoxingRuntimeLayer.Call constructorRuntime)).lift
        (IsScalarRuntimeLayer.Call boxingRuntime)).lift
        (ScalarSetRuntimeLayer.Call isScalarRuntime program)).lift
        (RefCountRuntimeLayer.Call scalarSetRuntime)
    scalarBoxing :=
      (((ScalarBoxingRuntimeLayer.includes_extend constructorRuntime).lift
        (IsScalarRuntimeLayer.Call boxingRuntime)).lift
        (ScalarSetRuntimeLayer.Call isScalarRuntime program)).lift
        (RefCountRuntimeLayer.Call scalarSetRuntime)
    isScalar :=
      ((IsScalarRuntimeLayer.includes_extend boxingRuntime).lift
        (ScalarSetRuntimeLayer.Call isScalarRuntime program)).lift
        (RefCountRuntimeLayer.Call scalarSetRuntime)
    scalarSet :=
      (ScalarSetRuntimeLayer.includes_extend isScalarRuntime program).lift
        (RefCountRuntimeLayer.Call scalarSetRuntime)
    refCount := RefCountRuntimeLayer.includes_extend scalarSetRuntime }

end DataRuntimeIncludes

end CertiLean.CompCert.V318.Concrete.Runtime
