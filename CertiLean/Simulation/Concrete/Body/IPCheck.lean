/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck
public import CertiLean.Source.Claim.IPCall

/-!
# The result type of address conversion

Parse failure is an immediate object. Successful conversions return pointers.
-/

@[expose] public section

namespace CertiLean.Source.Model.IPOp

open Lean CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC.Simulation

/-- A checked object type accepts all three return paths. -/
theorem generatedValueType {op : IPOp} {args s t r} {type : Expr}
    (typed : ExternResultType none type)
    (step : op.Step args s t r) : GeneratedValueType r type := by
  obtain ⟨_, _, x, _, _, _, _, eq⟩ := step
  obtain rfl : r = (op.run x s).2 := (congrArg Prod.snd eq).symm
  cases op with
  | render => exact .heap _ _ typed
  | parse p =>
    simp only [run]
    cases p.read x with
    | none => exact .tagged _ _ typed
    | some => exact .heap _ _ typed

end CertiLean.Source.Model.IPOp
