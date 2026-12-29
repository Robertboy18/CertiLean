/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

import all Lean.Compiler.LCNF.ElimDead
import all CertiLean.Passes.ElimDead.Primitive
import all Std.Data.TreeMap.Lemmas
import all Std.Data.DTreeMap.Lemmas
import CertiLean.Tactic.Axioms

/-!
# Lean's dead-let analysis on impure LCNF

The compiler's actual collectors implement CertiLean's liveness updates.
For state-neutral let chains, the backwards sweep preserves the final heap
and every local observed by the continuation. This checks the transparent
decisions in Lean 4.37's pass. Its recursive driver is a partial definition.
-/

open Lean Lean.Compiler.LCNF CertiLean.Runtime

namespace CertiLean.Toolchain.DeadLets

/-- The argument scan agrees for every starting set and argument array,
including erased arguments. -/
theorem arguments (used : UsedLocalDecls) (args : Array (Arg .impure)) :
    collectLocalDeclsArgs used args = deadCollectArgs used args := by
  have eq : @collectLocalDeclsArg .impure = deadCollectArg := by
    funext s a
    cases a <;> first | rfl | contradiction
  unfold collectLocalDeclsArgs deadCollectArgs
  rw [eq]

/-- The compiler and the proof model collect the same locals for every
impure let value, including closure application, reuse and partial calls. -/
theorem collect (used : UsedLocalDecls) (v : LetValue .impure) :
    collectLocalDeclsLetValue used v = deadCollectLetValue used v := by
  cases v <;> try contradiction
  all_goals simp [collectLocalDeclsLetValue, deadCollectLetValue, arguments]

/-- This characterizes the compiler's deletion filter, including zero-argument
full applications. A true decision alone does not establish state neutrality. -/
theorem filter (v : LetValue .impure) :
    v.safeToElim = deadLetValueSafeToElim v := by
  cases v <;> first | rfl | contradiction

/-- Every live local stays live, and all runtime operands become live. -/
theorem operands (used : UsedLocalDecls) (v : LetValue .impure) :
    let before := collectLocalDeclsLetValue used v
    UsedLocalDecls.Extends used before ∧ LetValue.LiveIn before v := by
  rw [collect]
  exact ⟨deadCollectLetValue_extends used v, deadCollectLetValue_live used v⟩

/-- Backwards sweep over a let prefix. The transfer function, retention test
and execution order are the ones in the let branch of Lean's `Code.elimDead`. -/
def sweep (out : UsedLocalDecls) :
    List (LetDecl .impure) → UsedLocalDecls × List (LetDecl .impure)
  | [] => (out, [])
  | d :: ds =>
    let (s, tail) := sweep out ds
    if s.contains d.fvarId || !d.value.safeToElim then
      (collectLocalDeclsLetValue s d.value, d :: tail)
    else
      (s, tail)

/-- A sweep only deletes declarations. The surviving instructions are
unchanged and in source order, for all impure let chains. -/
theorem sublist (out : UsedLocalDecls) (ds : List (LetDecl .impure)) :
    (sweep out ds).2.Sublist ds := by
  induction ds with
  | nil => exact .slnil
  | cons d ds ih =>
    rw [sweep]
    generalize sweep out ds = pair at ih ⊢
    obtain ⟨s, tail⟩ := pair
    dsimp only at ih ⊢
    split
    · exact .cons_cons d ih
    · exact .cons d ih

/-- One backwards pass suffices. Running it again with the same live-out
set changes neither the selected declarations nor the live-in set. This
also covers effectful calls and allocating values. -/
theorem idempotent (out : UsedLocalDecls) (ds : List (LetDecl .impure)) :
    sweep out (sweep out ds).2 = sweep out ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [sweep]
    generalize sweep out ds = pair at ih ⊢
    obtain ⟨s, tail⟩ := pair
    dsimp only at ih ⊢
    split
    · rename_i keep
      dsimp only
      rw [sweep, ih]
      dsimp only
      rw [ite_eq_left keep]
    · exact ih

/-- Execute a let prefix in CertiLean's concrete boxing semantics, leaving
the state just before the continuation. -/
inductive Runs (p : Primitives) : List (LetDecl .impure) → State → State → Prop where
  | nil (s) : Runs p [] s s
  | cons {d : LetDecl .impure} {ds s t v u} :
      EvalLet (model p.withConcreteBoxing) s d.type d.value t v →
      Runs p ds (t.write d.fvarId v) u →
      Runs p (d :: ds) s u

/-- On arbitrary state-neutral let chains, a terminating source run is
matched from any state agreeing on the compiler's live inputs. The states
after the prefix agree on the heap, allocation cursor and all locals needed
by the continuation. No freshness or distinctness of binders is assumed. -/
theorem sweep_sound {p : Primitives} {ds : List (LetDecl .impure)}
    {s t u : State} (out : UsedLocalDecls) (run : Runs p ds s u)
    (neutral : ∀ d ∈ ds, LetValue.StateNeutral d.value)
    (agree : State.AgreesOnUsed (sweep out ds).1 s t) :
    ∃ v, Runs p (sweep out ds).2 t v ∧ State.AgreesOnUsed out u v := by
  induction run generalizing t with
  | nil s => exact ⟨t, .nil t, agree⟩
  | @cons d ds s m r u step _ ih =>
    have hn := neutral d (by simp)
    have rest := fun a h => neutral a (List.mem_cons_of_mem d h)
    rw [sweep] at agree ⊢
    generalize sweep out ds = pair at agree ih ⊢
    obtain ⟨live, tail⟩ := pair
    dsimp only at agree ih ⊢
    split at agree
    · rename_i keep
      rw [ite_eq_left keep]
      have matchStep := State.AgreesOnUsed.evalLet_stateNeutral agree
        (operands live d.value).2 hn step
      have preserve := State.AgreesOnUsed.mono (operands live d.value).1 agree
      have unchanged := EvalLet.state_eq_of_stateNeutral hn step
      subst m
      obtain ⟨v, result, final⟩ := ih rest (State.AgreesOn.write preserve d.fvarId r)
      exact ⟨v, .cons matchStep result, final⟩
    · rename_i drop
      rw [ite_eq_right drop]
      have dead : live.contains d.fvarId = false := by
        simp at drop
        exact drop.1
      exact ih rest (State.AgreesOn.trans (EvalLet.deadWrite_agrees hn dead step) agree)

#assert_axioms arguments collect filter operands sublist idempotent sweep_sound

end CertiLean.Toolchain.DeadLets
