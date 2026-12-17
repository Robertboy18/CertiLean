/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation.ByteIndexRefinement

namespace CertiLean.EndToEnd.ByteIndex

open Lean Compiler.LCNF CompCert.V318

/-- Each explicit constructor arm returns its own index as a natural literal. There is no
default arm, so a byte which matches no constructor gives no returning source execution. -/
inductive LiteralIndexArms : List (Alt .impure) → Prop where
  | nil : LiteralIndexArms []
  | cons {info : CtorInfo} {value : LetDecl .impure} {rest : List (Alt .impure)}
      (literal : value.value = .lit (.nat info.cidx)) (tail : LiteralIndexArms rest) :
      LiteralIndexArms (.ctorAlt info (.let value (.return value.fvarId)) :: rest)

private theorem LiteralIndexArms.selected {arms : List (Alt .impure)} (shape : LiteralIndexArms arms)
    {tag : Nat} {code : Code .impure} (hit : selectAlt? tag arms = some code) :
    ∃ value : LetDecl .impure, code = .let value (.return value.fvarId) ∧
      value.value = .lit (.nat tag) := by
  induction shape with
  | nil => simp [selectAlt?, findCtorBody?, findDefaultBody?] at hit
  | @cons info value rest literal tail induction =>
    by_cases same : info.cidx = tag
    · simp [selectAlt?, findCtorBody?, same] at hit
      exact ⟨value, hit.symm, same ▸ literal⟩
    · apply induction
      simpa [selectAlt?, findCtorBody?, findDefaultBody?, same] using hit

/-- A returning arm reads an immediate literal and changes only locals. -/
theorem LiteralIndexArms.exec_atTag {cases : Cases .impure} (shape : LiteralIndexArms cases.alts.toList)
    {primitives : Runtime.Primitives} (sound : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {state : Runtime.State} {value : Runtime.Value} {tag : Nat} (input : state.read cases.discr = some value)
    (seen : value.caseTag? state = some tag) (small : tag < Runtime.smallNatBound RuntimeLimits.lean64)
    {joins outcome} (execution : Exec (Runtime.model primitives) joins state (.cases cases) outcome) :
    ∃ final : Runtime.State, outcome = .returned (.tagged tag) final ∧
      final.heap = state.heap ∧ final.next = state.next := by
  obtain ⟨discr, _, arm, read, observed, hit, run⟩ := (Exec.cases_iff ..).mp execution
  obtain rfl := Option.some.inj (read.symm.trans input)
  obtain rfl := Option.some.inj (observed.symm.trans seen)
  obtain ⟨decl, rfl, literal⟩ := shape.selected hit
  obtain ⟨_, _, eval, returned⟩ := (Exec.let_iff ..).mp run
  rw [literal] at eval
  obtain ⟨rfl, rfl⟩ := EmitC.Simulation.naturalImmediateSourceResult sound small eval
  obtain ⟨_, read, eq⟩ := (Exec.return_iff ..).mp returned
  obtain rfl := Option.some.inj (read.symm.trans (Source.Model.read_write_same ..))
  exact ⟨_, eq, rfl, rfl⟩

/-- A byte discriminant always fits the immediate-natural range. -/
theorem LiteralIndexArms.exec_only {cases : Cases .impure} (shape : LiteralIndexArms cases.alts.toList)
    {primitives : Runtime.Primitives} (sound : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {byte : UInt8} {state : Runtime.State} (input : state.read cases.discr = some (.scalar (.uint8 byte)))
    {joins outcome} (execution : Exec (Runtime.model primitives) joins state (.cases cases) outcome) :
    ∃ final : Runtime.State, outcome = .returned (.tagged byte.toNat) final ∧
      final.heap = state.heap ∧ final.next = state.next :=
  shape.exec_atTag sound input rfl (Nat.lt_trans byte.toNat_lt_size (by decide)) execution

/-- The checked byte-index caller refines a literal-arm source even on runtimes which do
not satisfy the box, tag and release laws of the newer impure implementation. -/
theorem Prepared.refines_literalIndexCases {recording root} (prepared : Prepared recording root)
    (checks : prepared.candidate.Checked) (parameter : Param .impure) (type_eq : parameter.type = ImpureType.uint8)
    (cases : Cases .impure) (discr_eq : cases.discr = parameter.fvarId) (arms : LiteralIndexArms cases.alts.toList) :
    Refines prepared.entryProgram prepared.entryFunction [parameter] (.cases cases)
      (fun primitives => Runtime.LiteralRefinement primitives RuntimeLimits.lean64) := by
  apply FramedByteRuns.refines (payload := UInt8.toNat)
  refine ⟨type_eq, fun byte => Nat.lt_trans byte.toNat_lt_size (by decide), ?_, ?_⟩
  · intro primitives sound byte outcome execution
    exact arms.exec_only sound (discr_eq ▸ Source.Model.read_write_same ..) execution
  · intro runtime byte memory continuation
    obtain ⟨final, frame, steps⟩ := prepared.candidate.framedSteps prepared.linked checks byte runtime memory
    exact ⟨final, _, frame, steps continuation⟩

end CertiLean.EndToEnd.ByteIndex
