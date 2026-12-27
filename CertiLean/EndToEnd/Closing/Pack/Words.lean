/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Pack.Source

/-!
# Calls of modeled externs on tagged words

An initializer such as `_closed_1 := Int.neg _closed_0` calls a modeled extern on tagged words. When
the result is a tagged word too, the call neither reads nor changes the heap
(`Source.Model.Prim.eq_of_tagged`), so it runs from every state. `wordCall?` evaluates these calls by
the executable form of the externs (`Source.Model.prim?`), and `wordCall?_sound` gives it the
contract of a call handler (`SoundWith`), for every module and every table of stored values.
-/

@[expose] public section

namespace CertiLean

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Ownership.Invariant
open CertiLean.Runtime

/-- The value is a tagged word. -/
def _root_.CertiLean.Runtime.Value.isTagged : Value → Bool
  | .tagged _ => true
  | _ => false

/-- **A call of a modeled extern on tagged words that returns a tagged word keeps the state.** Only a
result on the heap allocates or counts, and only a heap argument is read. -/
theorem Source.Model.Prim.eq_of_tagged {f : Name} {vs : List Value} {s s' : State} {r : Value}
    (call : Source.Model.Prim f vs s s' r) (arguments : ∀ v ∈ vs, v.isTagged = true)
    (result : r.isTagged = true) : s' = s := by
  have literal : ∀ {n : Nat} {s s' : State} {r : Value}, r.isTagged = true →
      LiteralEvaluation RuntimeLimits.lean64 (.nat n) s s' r → s' = s := by
    intro n s s' r tagged run
    cases run with
    | natImmediate => rfl
    | natMPZ => exact Bool.noConfusion tagged
  induction call with
  | natAdd _ _ hr | natSub _ _ hr | natMul _ _ hr | natDiv _ _ hr | natLand _ _ hr | natLor _ _ hr
  | natXor _ _ hr | natShiftRight _ _ _ hr => exact literal result hr
  | intOfNat _ hr =>
      rcases hr with ⟨_, same, _⟩ | ⟨_, _, _, rfl⟩
      · exact same
      · exact Bool.noConfusion result
  | intArith _ _ hr =>
      unfold Source.Model.IntOp.Result at hr
      split at hr
      · rw [hr.1] at result
        exact Bool.noConfusion result
      · rcases hr with ⟨_, same, _⟩ | ⟨_, _, rfl⟩
        · exact same
        · exact Bool.noConfusion result
  | cAlias _ _ _ ih => exact ih arguments result
  | natMod _ _ hr =>
      unfold Source.Model.NatModResult at hr
      split at hr
      · rw [hr.1] at result
        exact Bool.noConfusion result
      · exact literal result hr
  | @intNatAbs s kept s' i va r _ hk hr =>
      have kept_eq : kept = s := by
        cases va with
        | tagged => exact hk
        | heap => exact Bool.noConfusion (arguments _ (List.mem_singleton_self _))
        | scalar => exact hk
      exact (literal result hr).trans kept_eq
  | _ => rfl

namespace EndToEnd.Closing.Pack

/-- Evaluate a call of a modeled extern on tagged words that returns a tagged word, by
`Source.Model.prim?`. A name with a stored value (`stored`) is a closed term, not an extern. -/
def wordCall? (stored : Name → Option Value) : Handler := fun f vs s =>
  if (stored f).isNone && vs.all Value.isTagged then
    match Source.Model.prim? f vs s with
    | some (_, .tagged n) => some (s, .tagged n)
    | _ => none
  else none

/-- Each call that `wordCall?` evaluates is a source call that keeps the state, in every module. -/
theorem wordCall?_sound {scalars : Bool} {P : List (Decl .impure)} {stored : Name → Option Value}
    {names : List Name} {value : Name → Value} :
    SoundWith scalars P stored names value (wordCall? stored) := by
  intro base w s t f vs v _ frame _ eq
  unfold wordCall? at eq
  split at eq
  · rename_i ok
    obtain ⟨other, words⟩ := Bool.and_eq_true_iff.mp ok
    split at eq
    · rename_i later n found
      cases eq
      have call := Source.Model.prim?_iff.mp found
      obtain rfl := Source.Model.Prim.eq_of_tagged call (List.all_eq_true.mp words) rfl
      refine ⟨Source.closedCall_prim ?_, frame, trivial, fun _ _ h => h⟩
      rw [Primitives.withWarmCells_call_other (Option.isNone_iff_eq_none.mp other)]
      exact call
    · contradiction
  · contradiction

end EndToEnd.Closing.Pack

end CertiLean
