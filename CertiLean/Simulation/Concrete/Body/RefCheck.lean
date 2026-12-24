/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Simulation.Concrete.Body.ArrayCheck
import CertiLean.Source.Claim.RefCall

/-! # Result types of reference operations -/

namespace CertiLean.Source.Model.RefOp

open Lean CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC.Simulation

/-- Allocations return pointers. A successful read returns an object value. -/
theorem generatedValueType {op : RefOp} {arguments state finalState result} {type : Expr}
    (typed : ExternResultType none type) (step : op.Step arguments state finalState result) :
    GeneratedValueType result type := by
  cases op with
  | make k =>
    obtain ⟨_, -, -, eq⟩ := step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .heap _ _ typed
  | get =>
    obtain ⟨_, _, _, _, _, _, -, -, -, -, inc⟩ := step
    cases inc with
    | taggedChecked => exact .tagged _ _ typed
    | heap => exact .heap _ _ typed

end CertiLean.Source.Model.RefOp
