/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Body.ByteArrayCheck
public import CertiLean.Source.Claim.ByteWrite

/-!
# Result types of byte writes

Both the original destination and a fresh copy are object pointers. Reads use their existing types.
-/

@[expose] public section

namespace CertiLean.Source.Model.ByteWriteOp

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Writes return an object, so the checker expects no scalar result type. -/
def resultScalar : ByteWriteOp → Option Name
  | .read op => op.resultScalar
  | .getBang => some ``UInt8
  | .empty | .push | .copySlice => none

/-- Every step has the checked result type. -/
theorem generatedValueType {op : ByteWriteOp} {arguments state finalState result} {type : Expr}
    (typed : ExternResultType op.resultScalar type)
    (step : op.Step arguments state finalState result) : GeneratedValueType result type := by
  cases op with
  | read op => exact ByteArrayOp.generatedValueType (op := op) typed step
  | getBang =>
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, rfl⟩ := step
    have scalar : type = ImpureType.uint8 := typed
    subst scalar
    exact .scalar _
  | empty =>
    obtain ⟨_, _, _, _, rfl⟩ := step
    exact .heap _ _ typed
  | push | copySlice =>
    simp only [Step, WriteStep] at step
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, action⟩ := step
    cases action <;> exact .heap _ _ typed

end CertiLean.Source.Model.ByteWriteOp
