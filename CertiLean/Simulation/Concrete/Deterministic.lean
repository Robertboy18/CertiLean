/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Deterministic
public import CertiLean.Simulation.Concrete.Inline

/-!
# Determinism of the concrete Clight steps

`stepFunctional`: the concrete model `clightModel program runtime` and its Clight1 function entry
satisfy `ClightSemantics.StepFunctional`, so a step of the concrete model from a state that calls
no external function is deterministic (`ClightSemantics.Step.unique`), in particular a step from a
state of a call of a function with a call-free body (`ClightSemantics.CallFreeState.step_unique`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Laws

open CertiLean.CompCert.V318

/-- The concrete model and its Clight1 function entry satisfy the hypotheses of
`ClightSemantics.Step.unique`. -/
theorem stepFunctional (program : CheckedProgram) (runtime : Runtime.Interface) :
    ClightSemantics.StepFunctional (clightModel program runtime)
      (Clight1FunctionEntry program runtime) where
  dereference_unique h h' := Option.some.inj (h.symm.trans h')
  pointerValue_injective h := by cases h; exact ⟨rfl, rfl⟩
  assign_unique h h' := Option.some.inj (h.symm.trans h')
  freeLocals_unique h h' := Option.some.inj (h.symm.trans h')
  entry_unique h h' :=
    ClightSemantics.FunctionEntry1.unique (model := clightModel program runtime)
      (allocator := allocator program runtime) (fun h h' => Prod.mk.inj (h.symm.trans h'))
      (fun h h' => Option.some.inj (h.symm.trans h')) h h'

end CertiLean.CompCert.V318.Concrete.Laws
