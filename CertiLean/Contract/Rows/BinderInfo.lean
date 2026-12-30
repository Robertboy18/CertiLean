/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Claim
public import CertiLean.Contract.Rows.Claim
public import CertiLean.Simulation.Rows.UInt8
import all Lean.Expr

/-!
# The byte representation of binder information

Lean.Expr declares `BinderInfo.toUInt64` with the same C implementation
as `UInt8.toUInt64`. The argument is the constructor index of the enum,
represented by a byte. Checking all constructors identifies the result
of widening that byte with the Lean definition.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Binder

open CertiLean.CompCert.V318 Concrete
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim

variable {p : CheckedProgram} {rt : Runtime.Interface} {first : Clight.Ident}

/-- The runtime representation is the enumeration index. -/
def arguments (a : Lean.BinderInfo) : List Value :=
  [.int (UInt8.ofNat a.ctorIdx).toUInt32]

theorem computes (a : Lean.BinderInfo) :
    Computes p rt (UIntHeaderClight.conversion .uint8 .uint64 first)
      (arguments a) (.long a.toUInt64) := by
  have run := UInt8.computes_toUInt64 (program := p) (runtime := rt) (first := first)
    (UInt8.ofNat a.ctorIdx)
  cases a <;> exact run

/-- Every execution returns the Lean value of the binder's index. -/
@[header_total Lean.BinderInfo.toUInt64 "lean_uint8_to_uint64"]
theorem total :
    TotalCorrect (clightSystem p rt (UIntHeaderClight.conversion .uint8 .uint64 first))
      (clightCallInputs p rt arguments)
      (clightOutputs p rt Value.long fun _ _ => Value.long.inj)
      Lean.BinderInfo.toUInt64 :=
  totalCorrect_of_computes (fun _ _ => Value.long.inj) rfl computes

end CertiLean.Tactic.Header.Binder
