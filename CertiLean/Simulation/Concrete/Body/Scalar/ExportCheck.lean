/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck
public import CertiLean.Source.Claim.ScalarExport

/-!
# The LCNF result types of the exported functions on scalars

A call of an exported function on scalars returns an unboxed scalar of the result kind of its row.
-/

@[expose] public section

namespace CertiLean.Source

open Lean Lean.Compiler.LCNF

/-- The Lean type whose unboxed values have the row kind. -/
def RowKind.typeName : RowKind → Name
  | .word .uint8 => ``UInt8
  | .word .uint16 => ``UInt16
  | .word .uint32 => ``UInt32
  | .word .uint64 => ``UInt64
  | .word .usize => ``USize
  | .float => ``Float
  | .float32 => ``Float32

/-- The impure type of a scalar of the kind. -/
theorem RowKind.impureType_scalar (kind : RowKind) (w : kind.Word) :
    (kind.scalar w).impureType = .const kind.typeName [] := by
  rcases kind with (_ | _ | _ | _ | _) | _ | _ <;> rfl

namespace Model.ScalarOp

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation

/-- The scalar type of the result. -/
def resultScalar (op : ScalarOp) : Option Name :=
  some op.row.result.typeName

/-- Every source step returns a value of the type checked at its call site. -/
theorem generatedValueType {op : ScalarOp} {arguments state finalState result} {type : Expr}
    (typed : ExternResultType op.resultScalar type)
    (step : op.Step arguments state finalState result) : GeneratedValueType result type := by
  obtain ⟨-, called⟩ := step
  obtain ⟨_, -, called⟩ := Option.bind_eq_some_iff.1 called
  obtain ⟨word, -, rfl⟩ := Option.map_eq_some_iff.1 called
  obtain rfl : type = .const op.row.result.typeName [] := typed
  rw [← RowKind.impureType_scalar _ word]
  exact .scalar _

end Model.ScalarOp
end CertiLean.Source
