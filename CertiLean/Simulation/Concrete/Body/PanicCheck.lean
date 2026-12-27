/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck
public import CertiLean.Source.Claim.PanicCall

/-!
# The LCNF result type of `panicCore`

A panic returns its default value, an object: the code calls it at the types that emit to
`lean_object *` only, and a scalar default value is boxed before the call.
-/

@[expose] public section

namespace CertiLean.Source.Model.PanicOp

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation

/-- Every source step returns a value of the type checked at its call site. -/
theorem generatedValueType {op : PanicOp} {arguments state finalState result} {type : Expr}
    (typed : ExternResultType none type) (step : op.Step arguments state finalState result) :
    GeneratedValueType result type := by
  cases op
  obtain ⟨_, _, _, _, -, -, taken, -⟩ := step
  cases taken with
  | taggedChecked payload => exact .tagged _ _ typed
  | heap => exact .heap _ _ typed

end CertiLean.Source.Model.PanicOp
