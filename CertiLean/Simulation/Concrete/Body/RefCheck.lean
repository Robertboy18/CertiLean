/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck
public import CertiLean.Source.Claim.RefCall

/-! # Result types of reference operations -/

@[expose] public section

namespace CertiLean.Source.Model.RefOp

open Lean CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC.Simulation

/-- Allocations return pointers. A read, a `swap` and a `take` return an object value, and a `put`
or an initial state token returns the tagged `()`. -/
theorem generatedValueType {op : RefOp} {arguments state finalState result} {type : Expr}
    (typed : ExternResultType none type) (step : op.Step arguments state finalState result) :
    GeneratedValueType result type := by
  cases op with
  | token =>
    obtain ⟨_, _, -, -, -, rfl⟩ := step
    exact .tagged _ _ typed
  | make k =>
    obtain ⟨_, -, -, eq⟩ := step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .heap _ _ typed
  | get =>
    obtain ⟨_, _, _, _, _, _, -, -, -, -, inc⟩ := step
    cases inc with
    | taggedChecked => exact .tagged _ _ typed
    | heap => exact .heap _ _ typed
  | swap =>
    obtain ⟨_, _, _, _, _, _, -, -, object, -⟩ := step
    exact .of_isObject object typed
  | take =>
    obtain ⟨_, _, _, _, -, object, -⟩ := step
    exact .of_isObject object typed
  | put =>
    obtain ⟨_, _, _, _, _, _, -, -, rfl, -⟩ := step
    exact .tagged _ _ typed

end CertiLean.Source.Model.RefOp
