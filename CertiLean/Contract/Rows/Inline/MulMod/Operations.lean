/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Rows.Log2
public import CertiLean.Contract.Rows.Inline.MulMod.Body

/-! The arithmetic expressions and guards in the portable multiplication
loop, evaluated by the concrete Clight model. The integer literal 1
is a signed int that the usual arithmetic conversions widen. -/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.MulMod

open CertiLean.CompCert.V318 ClightSemantics Concrete
open CertiLean.EmitC ScalarClight

variable {p : CheckedProgram} {rt : Runtime.Interface}

abbrev Binary (p : CheckedProgram) (rt : Runtime.Interface) (mem : Memory.State)
    (op : Clight.BinaryOperation) (a b v : UInt64) : Prop :=
  (clightModel p rt).binary op (.long a) uint64Type (.long b) uint64Type mem = some (.long v)

theorem plus (a b : UInt64) (mem : Memory.State) : Binary p rt mem .add a b (a + b) := by
  simp [Binary, header_simp]
  rfl

theorem minus (a b : UInt64) (mem : Memory.State) : Binary p rt mem .sub a b (a - b) := by
  simp [Binary, header_simp]
  rfl

theorem times (a b : UInt64) (mem : Memory.State) : Binary p rt mem .mul a b (a * b) := by
  simp [Binary, header_simp]

theorem remainder (a b : UInt64) (hb : b ≠ 0) (mem : Memory.State) :
    Binary p rt mem .mod a b (a % b) := by
  simp [Binary, header_simp, hb]

theorem shr (b : UInt64) (mem : Memory.State) :
    (clightModel p rt).binary .shiftRight (.long b) uint64Type (.int 1) signedIntType mem =
      some (.long (b >>> 1)) := by
  simp [header_simp, signedIntType]

theorem bit (b : UInt64) (mem : Memory.State) :
    (clightModel p rt).binary .and (.long b) uint64Type (.int 1) signedIntType mem =
      some (.long (b &&& 1)) := by
  simp [header_simp, signedIntType, UIntType.toLong_one]
  rfl

theorem truth (b : UInt64) (mem : Memory.State) :
    (clightModel p rt).boolValue (.long b) uint64Type mem = some (decide (b ≠ 0)) := by
  by_cases h : b = 0 <;> simp [header_simp, h]

theorem zero_cast (mem : Memory.State) :
    (clightModel p rt).cast (.int 0) signedIntType uint64Type mem = some (.long 0) := rfl

def Guard (p : CheckedProgram) (rt : Runtime.Interface) (mem : Memory.State)
    (op : Clight.BinaryOperation) (a : UInt64) (b : Value) (t : Clight.CType)
    (decision : Bool) : Prop :=
  ∃ v, (clightModel p rt).binary op (.long a) uint64Type b t mem = some v ∧
    (clightModel p rt).boolValue v signedIntType mem = some decision

theorem ge (a b : UInt64) (mem : Memory.State) :
    Guard p rt mem .greaterEqual a (.long b) uint64Type (decide (a ≥ b)) := by
  by_cases h : b.toNat ≤ a.toNat <;>
    simp [Guard, header_simp, signedIntType, BitVec.ule, UInt64.le_iff_toNat_le, h]

theorem neZero (b : UInt64) (mem : Memory.State) :
    Guard p rt mem .notEqual b (.int 0) signedIntType (decide (b ≠ 0)) := by
  by_cases h : b = 0 <;> simp [Guard, header_simp, signedIntType, h]

theorem eqZero (m : UInt64) (mem : Memory.State) :
    Guard p rt mem .equal m (.int 0) signedIntType (decide (m = 0)) := by
  by_cases h : m = 0 <;> simp [Guard, header_simp, signedIntType, h]

theorem eqOne (m : UInt64) (mem : Memory.State) :
    Guard p rt mem .equal m (.int 1) signedIntType (decide (m = 1)) := by
  by_cases h : m = 1 <;> simp [Guard, header_simp, signedIntType, UIntType.toLong_one, h]
  have ne : m.toBitVec ≠ 1#64 := mt (UInt64.toBitVec_inj (a := m) (b := 1)).mp h
  rw [ite_eq_right ne]
  rfl

end CertiLean.Tactic.Header.Inline.MulMod
