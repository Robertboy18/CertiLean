/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.DirectCall
public import CertiLean.Contract.Rows.Inline.Counts

/-!
# Passing borrowed arguments to an owning callee

The caller increments the reference counts of the arguments it borrows.
An index here is a position in the list of live operands, including the
closure if there is one. Replay the actual updates in order so that two
arguments can point at the same object. Only the counts may change.
-/

@[expose] public section

namespace CertiLean.EmitC.DirectCall

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline (Retains)
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement

local notation "ctx" => LP64ClightContext.context

/-- A retain selects a live operand. Only a checked retain accepts an immediate. -/
abbrev Borrow := Nat × Bool

namespace Borrow

/-- Both primitives increment an object. Only the first tests the low bit. -/
def name (b : Borrow) := if b.2 then "lean_inc" else "lean_inc_ref"

/-- The function address and the external call must agree. -/
def id (b : Borrow) := LP64ClightContext.sourceIdentifier (name b)

/-- The runtime primitive called by this instruction. -/
def external (b : Borrow) := RefCountRuntimeLayer.unaryExternal ctx (name b)

/-- The caller has to supply exactly these function definitions. -/
noncomputable def valid (i : Closing.Input) (b : Borrow) : Bool :=
  decide (id b ∉ (i.function.parameters ++ i.function.variables).map Prod.fst) &&
    decide (lookupKey (id b).toNat i.program.input.definitions =
      some (.function (.external (external b) [object] .void Clight.defaultCallingConvention)))

/-- The default name is unreachable. `Retained` supplies an in-range index. -/
def argument (names : List Clight.Ident) (j : Nat) : Clight.Ident :=
  names[j]?.getD .one

/-- Actual Clight statement, before the allocation of any temporaries. -/
def statement (names : List Clight.Ident) (b : Borrow) : Clight.Statement :=
  .sequence .skip (.call none
    (.variable (id b) (.function [object] .void Clight.defaultCallingConvention))
    [.variable (argument names b.1) object])

end Borrow

/-- A valid sequence of increments. Each effect is the runtime's `IncrementWord`,
on the memory produced by the preceding instruction. -/
inductive Retained (vs : List Value) : List Borrow → Memory.State → Memory.State → Prop where
  | nil (m) : Retained vs [] m m
  | cons {b : Borrow} {bs v m next final}
      (selected : vs[b.1]? = some v) (update : Retains m v next)
      (pointer : b.2 = false → ∃ block, v = .pointer block Offset.zero)
      (rest : Retained vs bs next final) : Retained vs (b :: bs) m final

variable {i : Closing.Input} {rt : Interface} {xs vs : List Value} {names : List Clight.Ident}
    {hs : List Borrow} {base m last : Memory.State}

/-- Incrementing a count never allocates a new block. -/
theorem Retained.frontier (h : Retained vs hs m last)
    (layer : hs ≠ [] → RefCountRuntimeLayer.Includes rt) : last.nextBlock = m.nextBlock := by
  induction h with
  | nil => rfl
  | cons _ step ptr _ ih =>
    have l := layer (by simp)
    exact (ih (fun _ => l)).trans (step.updates l _ ptr).frontier

private theorem operand {p : CheckedProgram} {params : List (Clight.Ident × Clight.CType)}
    {v : Value} {j : Nat} (args : Passes p rt params xs names vs) (atPos : vs[j]? = some v) :
    ParameterValueMember (model := clightModel p rt) (Borrow.argument names j) object v params xs := by
  induction args generalizing j with
  | nil => simp at atPos
  | cons head _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atPos
      subst v
      exact head
    | succ j => exact ih (j := j) atPos

/-- Retain the selected operands in the presence of the caller's fresh stack
frame. The post-memory differs from the logical heap only by fresh blocks. -/
theorem Retained.run {locals temps initial start}
    (h : Retained vs hs m last)
    (entry : FunctionEntry1 (clightModel i.program rt) (allocator i.program rt)
      i.function xs base locals temps initial)
    (args : Passes i.program rt i.function.parameters xs names vs)
    (ok : hs.all (Borrow.valid i) = true)
    (layer : hs ≠ [] → RefCountRuntimeLayer.Includes rt)
    (inside : m.validBlock = base.validBlock)
    (current : m.PreservesExistingBlocks start)
    (outside : initial.PreservesBlocksOutside base.validBlock start) :
    ∃ final tr, last.PreservesExistingBlocks final ∧
      initial.PreservesBlocksOutside base.validBlock final ∧
      ∀ k, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function ((hs.map (Borrow.statement names)).foldr .sequence k)
          .stop locals temps start) tr
        (.executing i.function k .stop locals temps final) := by
  induction h generalizing start with
  | nil => exact ⟨_, _, current, outside, fun _ => .refl _⟩
  | @cons b bs v m next final selected update ptr _ ih =>
    obtain ⟨check, rest⟩ := Bool.and_eq_true_iff.mp (List.all_cons ▸ ok)
    have l := layer (by simp)
    have change := update.updates l _ ptr
    obtain ⟨tr, first, kept, frame, called⟩ := change.run start current
    rw [inside] at frame
    have bound : next.validBlock = base.validBlock := by
      rw [← inside]
      unfold Memory.State.validBlock
      rw [change.frontier]
    obtain ⟨exit, trace, endHeap, same, more⟩ :=
      ih rest (fun _ => l) bound kept (outside.trans frame)
    obtain ⟨block, found, load⟩ := entry.parameterDereference
      (Laws.assignmentSeparation i.program rt)
      (Memory.functionEntry_localBlocksInjective i.program rt entry)
      (operand args selected)
      ((Laws.byValueAssignment i.program rt).byValueReadback (.pointer _ _) update.casts)
    have valid := (Memory.ActiveLocals.ofEntry entry).allocated.blockValid found
    have agree := outside.agrees block valid (fun old =>
      Laws.functionEntryPreexistingBlockDistinctFromLocals i.program rt entry old found rfl)
    have eval : EvalExprList (clightModel i.program rt) locals temps start
        [.variable (Borrow.argument names b.1) object] [object] [v] :=
      .cons (.lvalue (.local found) ((agree.load .int64 0).symm.trans load)) (update.casts start) .nil
    obtain ⟨absent, linked⟩ := Bool.and_eq_true_iff.mp check
    have target : ExternalTarget i.program i.function (Borrow.id b) (Borrow.external b)
        [object] .void Clight.defaultCallingConvention :=
      ⟨i.programCertificate.definitionNamesNodup,
       EndToEnd.mem_of_lookup (lookup_of_lookupKey (of_decide_eq_true linked)),
       of_decide_eq_true absent⟩
    exact ⟨exit, _, endHeap, same, fun k => .cons .sequence <| .cons .sequence <|
      .cons .skipSequence <| (target.callSteps (entry.localAbsent target.absent) eval called).trans
        (.cons .skipSequence (more k))⟩

end CertiLean.EmitC.DirectCall
