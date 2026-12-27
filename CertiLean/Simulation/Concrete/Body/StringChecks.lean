/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck
public import CertiLean.Source.Claim.FreshBytes
public import CertiLean.Source.Claim.StringTests

/-! # Result types of string and byte operations -/

@[expose] public section

namespace CertiLean.Source.Model

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation

theorem FreshBytesOp.generatedValueType {op : FreshBytesOp} {arguments state later result}
    {type : Expr} (typed : ExternResultType none type)
    (step : op.Step arguments state later result) : GeneratedValueType result type := by
  obtain ⟨_, _, _, _, -, -, -, -, -, rfl, -⟩ := step
  exact .heap _ _ typed

theorem StringTestOp.generatedValueType {op : StringTestOp} {arguments state later result}
    {type : Expr} (typed : ExternResultType (some ``UInt8) type)
    (step : op.Step arguments state later result) : GeneratedValueType result type := by
  obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := step
  obtain rfl : type = .const ``UInt8 [] := typed
  exact .scalar _

end CertiLean.Source.Model
