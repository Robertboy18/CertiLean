/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.Runtime
public import CertiLean.Simulation.Concrete.Layers.Closure
public import CertiLean.Simulation.Concrete.Layers.ClosureApplication

/-!
# Nested layers of closure applications

The callee of a closure application of `ClosureApplicationRuntimeLayer.extend program base` runs
over `base`, so a callee that applies closures itself needs a base with that layer.
`closureRuntime program base depth` has `depth` such layers. It has the traces, the functions and
the symbols of `base` and program (`closureRuntime_silent`, `findFunction_closureRuntime`,
`findSymbol_closureRuntime`), and the data and closure layers that `base` includes
(`DataRuntimeIncludes.closureRuntime`, `ClosureRuntimeLayer.Includes.closureRuntime`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- `base` with `depth` layers of the rules of `lean_apply_n`
(`ClosureApplicationRuntimeLayer.extend`): the callee of a closure application of one layer runs in
the layer below. -/
def closureRuntime (program : CheckedProgram) (base : Runtime.Interface) : Nat → Runtime.Interface
  | 0 => base
  | depth + 1 => ClosureApplicationRuntimeLayer.extend program (closureRuntime program base depth)

/-- A base runtime with one trace has one trace at every depth. -/
theorem closureRuntime_silent {program : CheckedProgram} {base : Runtime.Interface}
    (silent : ∀ trace : base.Trace, trace = base.emptyTrace) :
    ∀ (depth : Nat) (trace : (closureRuntime program base depth).Trace),
      trace = (closureRuntime program base depth).emptyTrace
  | 0 => silent
  | depth + 1 => closureRuntime_silent silent depth

/-- The functions of a program are the same at every depth: a layer adds only external calls. -/
theorem findFunction_closureRuntime {program : CheckedProgram} {base : Runtime.Interface}
    {value : Value} :
    ∀ depth, (clightModel program (closureRuntime program base depth)).findFunction value =
      (clightModel program base).findFunction value
  | 0 => rfl
  | depth + 1 => findFunction_closureRuntime depth

/-- The symbols of a program are the same at every depth. -/
theorem findSymbol_closureRuntime {program : CheckedProgram} {base : Runtime.Interface}
    {identifier : Clight.Ident} :
    ∀ depth, (clightModel program (closureRuntime program base depth)).findSymbol identifier =
      (clightModel program base).findSymbol identifier
  | 0 => rfl
  | depth + 1 => findSymbol_closureRuntime depth

/-- The data layers that `base` includes are included at every depth. -/
theorem DataRuntimeIncludes.closureRuntime {program : CheckedProgram} {base : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} (includes : DataRuntimeIncludes base program ids) :
    ∀ depth, DataRuntimeIncludes (Runtime.closureRuntime program base depth) program ids
  | 0 => includes
  | depth + 1 => (includes.closureRuntime depth).lift _

/-- The closure layer that `base` includes is included at every depth. -/
theorem ClosureRuntimeLayer.Includes.closureRuntime {program : CheckedProgram}
    {base : Runtime.Interface} (includes : ClosureRuntimeLayer.Includes base) :
    ∀ depth, ClosureRuntimeLayer.Includes (Runtime.closureRuntime program base depth)
  | 0 => includes
  | depth + 1 => (includes.closureRuntime depth).lift _

end CertiLean.CompCert.V318.Concrete.Runtime
