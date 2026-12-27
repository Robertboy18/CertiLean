/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck
public import CertiLean.Source.Claim.NameCall

/-!
# The LCNF result types of the functions on names

The comparison of two names returns an unboxed `Bool`, a `UInt8`, and the hash of a string a `UInt64`.
-/

@[expose] public section

namespace CertiLean.Source.Model.NameOp

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation

/-- The scalar type of the result. -/
def resultScalar : NameOp → Option Name
  | .beq => some ``UInt8
  | .hash => some ``UInt64

/-- Every source step returns a value of the type checked at its call site. -/
theorem generatedValueType {op : NameOp} {arguments state finalState result} {type : Expr}
    (typed : ExternResultType op.resultScalar type)
    (step : op.Step arguments state finalState result) : GeneratedValueType result type := by
  cases op with
  | beq =>
    obtain ⟨_, _, _, _, _, -, -, -, -, rfl⟩ := step
    obtain rfl : type = .const ``UInt8 [] := typed
    exact .scalar _
  | hash =>
    obtain ⟨_, _, -, -, -, rfl⟩ := step
    obtain rfl : type = .const ``UInt64 [] := typed
    exact .scalar _

end CertiLean.Source.Model.NameOp
