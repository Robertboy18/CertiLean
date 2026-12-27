/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.Inline.Marks
public import CertiLean.Simulation.Contract
public import CertiLean.Source.Claim.ArrayRep

/-! # Array propagation on the clear layout of the array table -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayMark

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (ArrayFields)
open CertiLean.Tactic.Header.Inline
open CertiLean.Runtime.Header.Inline

/-- A live block of the ordinary array layout. In particular, the carrier at
offset four has `m_other = 0`. -/
def Clear (m : Memory.State) (b : Block) : Prop :=
  m.validBlock b ∧ ∃ n c, ArrayFields m b n c

/-- Lean 4.37.0, lean.h:1164–1167. On two ordinary array blocks the first test
returns the destination with no writes. No test of exclusiveness, consumption
of a reference or allocation occurs. The blocks may coincide. -/
def Call (args : List Value) (m : Memory.State) (v : Value) (after : Memory.State) : Prop :=
  ∃ src dst, args = [.pointer src Offset.zero, .pointer dst Offset.zero] ∧ Clear m src ∧
    Clear m dst ∧ after = m ∧ v = .pointer dst Offset.zero

/-- External prototype used by the inline-closure header. -/
def entry : Entry where
  spec := ⟨"lean_array_propagate_mark",
    List.replicate 2 (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := Call

/-- Every call in the specified domain has the immediate result, even for aliasing. -/
theorem returns {m : Memory.State} {src dst : Block} (source : Clear m src) (target : Clear m dst) :
    Call [.pointer src Offset.zero, .pointer dst Offset.zero] m (.pointer dst Offset.zero) m :=
  ⟨src, dst, rfl, source, target, rfl, rfl⟩

/-- The call returns the destination, and the memory stays as it is. -/
instance entry_exact : entry.Exact := .of_one fun first second => by
  obtain ⟨src, dst, rfl, -, -, rfl, rfl⟩ := first
  obtain ⟨src', dst', same, -, -, rfl, rfl⟩ := second
  obtain ⟨-, rfl⟩ : src = src' ∧ dst = dst' := by simpa using same
  exact ⟨rfl, rfl⟩

/-- Every admitted call runs the actual inline Clight body with exactly the stated
memory and result. The source carrier proves the branch test. -/
theorem runs {program : CheckedProgram} {runtime : Runtime.Interface}
    (within : (Linear.propagateMark .array).In program)
    {args m v after} (call : Call args m v after) :
    Updates program runtime m (Linear.propagateMark .array).function args after v := by
  obtain ⟨src, dst, rfl, ⟨valid, n, c, ⟨word, load⟩, -⟩, -, rfl, rfl⟩ := call
  have reads := ObjectBody.isMarked_reads (runtime := runtime) within.nodup
    (within.callee (.tail _ (.tail _ (.head _)))) (within.offsets otherField (.head _))
    valid load
  have clear : ObjectBody.otherByte (setHeaderTagOther word LeanHeader.constants.arrayTag 0) = 0 :=
    extractBitfield_otherByte_setHeaderTagOther _ _ _ (by decide)
  rw [clear] at reads
  exact ObjectBody.Shape.propagateMark_updates (shape := .array) (marked := false)
    within.nodup (within.callee (.tail _ (.head _))) (within.callee (.head _)) reads
    (fun _ => rfl) nofun

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ArrayMark
