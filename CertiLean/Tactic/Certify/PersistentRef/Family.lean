/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Operation
public import CertiLean.Tactic.Certify.PersistentRef.Ready
import all CertiLean.Source.Claim.CallFamily

/-! # The original reference family with the two additional access steps

Ordinary family dispatch is disjoint at the family level. Route all the
reference family through one table for the body check, including allocation,
while keeping the very same source relation in the reader statement.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.PersistentRef.Scheduled

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Model.PersistentRef
open CertiLean.Source.Model (ForeignAnswers RuntimeTable CallFamily RefOp)
open CheckedTable

variable {input : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {apply : Application}
  {gives : ForeignAnswers} {op : RefOp} {args : List SourceValue}
  {s t : CertiLean.Runtime.State} {v : SourceValue}

/-- Include every original operation, without changing its signature,
its ownership conditions or its contract for other threads. -/
def family (gives : ForeignAnswers) : Source.Model.CallTable RefOp :=
  { RefOp.table with Step := fun op args s t v =>
      CallFamily.Step gives (.fixed .refs) op args s t v ∨
      ∃ action : Op, op = action.base ∧ (scheduled gives).Step action args s t v }

/-- Bind every step to its actual C prototype. All return object words. -/
def familyBindings (program : CheckedProgram) : Bindings RefOp where
  fundef op := functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol)
  resultScalar _ := none

/-- Each ordinary allocation, read, exchange or token creation returns
an object. Get and swap share the proof for the two access rules. -/
theorem objectOfRef (step : op.Step args s t v) : v.IsObject := by
  cases op with
  | make k =>
    obtain ⟨_, _, _, eq⟩ := step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    trivial
  | get => exact Op.own_object (op := .get) (.inl step)
  | swap => exact Op.own_object (op := .swap) (.inl step)
  | take =>
    obtain ⟨_, _, _, _, _, object, _⟩ := step
    exact object
  | put =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := step
    trivial
  | token =>
    obtain ⟨_, _, _, _, _, rfl⟩ := step
    trivial

/-- The full step preserves the caller's locals and returns an object. -/
theorem familyFrame (step : (family gives).Step op args s t v) :
    (∀ x, t.read x = s.read x) ∧ v.IsObject := by
  rcases step with ordinary | ⟨act, rfl, run⟩
  · obtain ⟨_, _, ⟨before, own, after⟩, rfl, rfl, rfl, rfl⟩ :=
      CallFamily.Step.beside (kind := .fixed .refs) (op := op) ordinary
    exact ⟨fun x => (after.frame.1 x).trans ((RefOp.Step.reads (op := op) own x).trans
      (before.frame.1 x)), objectOfRef (op := op) own⟩
  · exact ⟨(frame run).1.1, (frame run).2⟩

/-- Moving ordinary calls into this table is exactly idempotent. In
particular all seven non-access operations keep their original steps. -/
theorem family_source (layout : file.Layout disjoint value) :
    file.source (family gives) value apply gives =
      file.source (scheduled gives) value apply gives := by
  unfold File.source CertiLean.Runtime.Primitives.withTable
  congr 1
  funext name args s t v
  apply propext
  constructor
  · rintro (old | ⟨op, rfl, ordinary | ⟨act, rfl, run⟩⟩)
    · exact .inl old
    · left
      change ((Source.Model.routePrims (.tables gives) file.smallTags).withWarmCells
        (file.stored value)).call op.name args s t v
      rw [CertiLean.Runtime.Primitives.withWarmCells_call_other
        (layout.unstored op.name (BodyFrame.family_mem (.fixed .refs) op))]
      exact .inr ⟨.fixed .refs, op, rfl, ordinary⟩
    · exact .inr ⟨act, rfl, run⟩
  · rintro (old | ⟨act, rfl, run⟩)
    · exact .inl old
    · exact .inr ⟨act.base, rfl, .inr ⟨act, rfl, run⟩⟩

end CertiLean.Tactic.Certify.PersistentRef.Scheduled
