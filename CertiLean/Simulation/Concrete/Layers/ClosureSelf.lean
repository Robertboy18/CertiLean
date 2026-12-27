/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Layers.ClosureDepth

/-!
# A runtime that applies closures in itself

`closureRuntime program base depth` has `depth` layers of the rules of `lean_apply_n`, and the callee of
an application runs one layer below. When the callee runs in `base` itself, the layers add nothing
(`closureRuntime_eq_self`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- **A runtime in which `lean_apply_n` runs its callee in the runtime itself is the runtime at every
nesting depth.** So a claim at any depth of nested applications is a claim in this runtime. -/
theorem closureRuntime_eq_self {program : CheckedProgram} {base : Runtime.Interface}
    (applies : ∀ {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
      {trace : base.Trace} {result : Value} {finalMemory : Memory.State},
      ClosureApplicationRuntimeLayer.Call program base external arguments memory trace result
          finalMemory →
        base.externalCall external arguments memory trace result finalMemory) :
    ∀ depth, closureRuntime program base depth = base
  | 0 => rfl
  | depth + 1 => by
      rw [closureRuntime, closureRuntime_eq_self applies depth]
      exact externalUnion_eq_of_included applies

end CertiLean.CompCert.V318.Concrete.Runtime
