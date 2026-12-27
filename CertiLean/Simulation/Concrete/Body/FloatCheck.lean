/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck
public import CertiLean.Source.Claim.FloatRead

/-!
# Result types of scalar-array reads

`size` returns an object word and `usize` a machine word. Both element accessors return an
unboxed double.
-/

@[expose] public section

namespace CertiLean.Source.Model.FloatOp

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation

/-- Only the size call returns a boxed value. -/
def resultScalar : FloatOp → Option Name
  | .size => none
  | .usize => some ``USize
  | .get | .uget => some ``Float

/-- Every successful step produces the type checked by the validator. -/
theorem generatedValueType {op : FloatOp} {arguments state finalState result} {type : Expr}
    (typed : ExternResultType op.resultScalar type)
    (step : op.Step arguments state finalState result) : GeneratedValueType result type := by
  cases op with
  | size =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := step
    exact .tagged _ _ typed
  | usize =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := step
    have scalar : type = ImpureType.usize := typed
    subst scalar
    exact .scalar _
  | get | uget =>
    obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, rfl⟩ := step
    have scalar : type = ImpureType.float := typed
    subst scalar
    exact .scalar _

end CertiLean.Source.Model.FloatOp
