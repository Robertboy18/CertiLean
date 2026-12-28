/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.IOCall
public import CertiLean.EndToEnd.Closing.Route.StartupFrame

/-! # A registered global's own storage

A pointer definition in the supplying file already has a writable block.
Its first byte distinguishes it from the static objects of the program.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Check a mutable LP64 pointer definition of the registered symbol.
An external declaration without storage fails this check. -/
noncomputable def pointerCheck (input : Closing.Input) (symbol : String) : Bool :=
  match input.evaluation.lowered.definitions.lookup (LP64ClightContext.sourceIdentifier symbol) with
  | some (.variable v) =>
    (v.info matches .pointer ..) && decide (Global.initDataListSize v.initializers = 8) &&
      !v.readonly && !v.volatile
  | _ => false

/-- Add the checked pointer to the globals protected by the initial
allocation. Its storage comes from the same file as the function. -/
theorem protect {input : Closing.Input} {symbol : String} {plan : StaticPlan}
    {codes : Name → Value} {reserve : Block → Prop} {first : BlockAllocation}
    {memory : Memory.State} (checked : pointerCheck input symbol = true)
    (start : plan.Start input.program.input input.programCertificate.surfaceUnit.items
      codes reserve first plan.state memory) :
    ∃ slot, (Global.ofProgram input.program.input).findSymbol
        (LP64ClightContext.sourceIdentifier symbol) = some slot ∧
      memory.validAccess .int64 slot 0 .writable = true ∧
      plan.Start input.program.input input.programCertificate.surfaceUnit.items codes
        (fun b => reserve b ∨ b = slot) first plan.state memory := by
  unfold pointerCheck at checked
  split at checked
  · rename_i v found
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
    obtain ⟨⟨⟨_, size⟩, readonly⟩, volatile⟩ := checked
    obtain ⟨slot, sym, valid, writable⟩ := Global.initialMemory_validAccess_writable _ memory
      (LP64ClightContext.sourceIdentifier symbol) v .int64 size (by decide) readonly volatile
      input.programCertificate.definitionNamesNodup
      (input.lowered_mem found (.inl (Global.isFinal_of_initDataListSize
        (by rw [size]; decide)))) start.1
    refine ⟨slot, sym, writable, start.1, start.2.1, ?_, rfl⟩
    rintro b (inside | rfl)
    · exact start.2.2.1 b inside
    · refine ⟨valid, fun a below eq => ?_⟩
      have firstByte : memory.hasPermission .current b 0 .writable = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp writable).1).1
      rw [← eq, start.2.1.notWritable a below 0] at firstByte
      contradiction
  · contradiction

end CertiLean.EndToEnd.IOPublication
