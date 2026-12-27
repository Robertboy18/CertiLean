/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Decision

/-! # Checked simplification of container observations before compilation -/

namespace CertiLean.Tactic.Decide

/-- For `len ≤ stop`, check the last `len` indices below `stop` in increasing order.
The kernel can stop at a witness even when a module hides `Nat.anyTR`. -/
@[expose] public def anyIndex (stop : Nat) (p : Nat → Bool) : (len : Nat) → Bool
  | 0 => false
  | k + 1 => p (stop - (k + 1)) || anyIndex stop p k

end CertiLean.Tactic.Decide

public meta section

namespace CertiLean.Tactic.Decide
open Lean Meta

/-- Changing the implementation of a decision preserves its Boolean result
when the two propositions are equal, even for different decision instances. -/
theorem decision_eq {p q : Prop} [i : Decidable p] [j : Decidable q] (h : p = q) :
    decide q = decide p := by
  exact decide_eq_decide.mpr (iff_of_eq h.symm)

/-- The visited suffix has exactly the indices between its endpoints. -/
private theorem anyIndex_iff (stop len : Nat) (p : Nat → Bool) (h : len ≤ stop) :
    anyIndex stop p len ↔ ∃ i, stop - len ≤ i ∧ i < stop ∧ p i := by
  induction len with
  | zero =>
    simp [anyIndex]
    exact fun _ lo hi => False.elim (Nat.not_le_of_lt hi lo)
  | succ k ih =>
    rw [anyIndex, Bool.or_eq_true, ih (by omega)]
    constructor
    · rintro (hp | ⟨i, lo, hi, hp⟩)
      · exact ⟨_, Nat.le_refl _, by omega, hp⟩
      · exact ⟨i, by omega, hi, hp⟩
    · rintro ⟨i, lo, hi, hp⟩
      by_cases eq : i = stop - (k + 1)
      · exact Or.inl (eq ▸ hp)
      · exact Or.inr ⟨i, by omega, hi, hp⟩

/-- Check a list range without constructing it. -/
theorem anyRange (n : Nat) (p : Nat → Bool) :
    (List.range n).any p = anyIndex n p n := by
  rw [Bool.eq_iff_iff, List.any_eq_true, anyIndex_iff _ _ _ (Nat.le_refl _)]
  simp

/-- Search for the first counterexample. -/
theorem allRange (n : Nat) (p : Nat → Bool) :
    (List.range n).all p = !anyIndex n (!p ·) n := by
  rw [List.all_eq_not_any_not, anyRange]

/-- Visit just the requested array indices, clipping the upper endpoint. -/
theorem anyArrayRange (n : Nat) (p : Nat → Bool) (start stop : Nat) :
    (Array.range n).any p start stop = anyIndex (min n stop) p (min n stop - start) := by
  rw [Bool.eq_iff_iff, Array.any_iff_exists, anyIndex_iff _ _ _ (Nat.sub_le ..)]
  simp only [Array.getElem_range, Array.size_range]
  constructor
  · rintro ⟨i, hi, hs, ht, hp⟩
    exact ⟨i, by omega, by omega, hp⟩
  · rintro ⟨i, lo, hi, hp⟩
    exact ⟨i, by omega, by omega, by omega, hp⟩

/-- The same clipped interval suffices for a universal condition. -/
theorem allArrayRange (n : Nat) (p : Nat → Bool) (start stop : Nat) :
    (Array.range n).all p start stop = !anyIndex (min n stop) (!p ·) (min n stop - start) := by
  rw [Array.all_eq_not_any_not, anyArrayRange]

/-- Choose only the families needed by this goal. A membership test can occur
inside a predicate and a size can occur in a bound, so inspect the entire term.
Rewrite before descending so that reducing the implicit stop argument of
`Array.any` or `Array.all` cannot prevent a match on the entire application. -/
def observationRules (p : Expr) : Array Name := Id.run do
  let mut rules := #[]
  if (p.find? fun e => e.isAppOfArity ``BEq.beq 4 && e.appFn!.appArg! == e.appArg!).isSome then
    rules := rules.push ``beq_self_eq_true
  if (p.find? fun e => e.isConstOf ``Membership.mem).isSome then
    rules := rules ++ #[``List.mem_range, ``Array.mem_range, ``List.mem_replicate, ``Array.mem_replicate,
      ``List.mem_reverse, ``Array.mem_reverse, ``List.mem_append, ``Array.mem_append,
      ``List.mem_toArray, ``Array.mem_toList_iff, ``Array.mem_push]
  if (p.find? fun e => e.isConstOf ``List.all || e.isConstOf ``List.any ||
      e.isConstOf ``Array.all || e.isConstOf ``Array.any).isSome then
    rules := rules ++ #[``List.all_replicate, ``Array.all_replicate, ``List.any_replicate, ``Array.any_replicate,
      ``List.all_reverse, ``Array.all_reverse, ``List.any_reverse, ``Array.any_reverse,
      ``List.all_append, ``Array.all_append, ``List.any_append, ``Array.any_append]
    if (p.find? fun e => e.isConstOf ``List.range || e.isConstOf ``Array.range).isSome then
      rules := rules ++ #[``List.all_map, ``Array.all_map, ``List.any_map, ``Array.any_map,
        ``allRange, ``anyRange, ``allArrayRange, ``anyArrayRange]
  unless (p.find? fun e => e.isConstOf ``List.length || e.isConstOf ``Array.size).isSome do
    return rules
  return rules ++ #[``List.length_range, ``List.length_map, ``Array.size_range,
    ``List.length_replicate, ``List.length_append, ``List.length_reverse, ``List.length_take,
    ``List.length_drop, ``List.length_zip, ``List.length_ofFn, ``List.length_finRange,
    ``List.length_range', ``List.length_set, ``List.length_modify, ``List.length_tail,
    ``List.size_toArray, ``Array.length_toList, ``Array.size_map, ``Array.size_replicate,
    ``Array.size_push, ``Array.size_append, ``Array.size_reverse, ``Array.size_pop,
    ``Array.size_zip, ``Array.size_extract, ``Array.size_ofFn, ``Array.size_finRange,
    ``Array.size_range', ``Array.size_set, ``Array.size_modify, ``Array.size_set!,
    ``Std.Rcc.length_toList, ``Std.Rco.length_toList, ``Std.Rci.length_toList,
    ``Std.Roc.length_toList, ``Std.Roo.length_toList, ``Std.Roi.length_toList,
    ``Std.Ric.length_toList, ``Std.Rio.length_toList, ``Std.Rii.length_toList]

/-- Fuse container observations before compiling. Require a proof of equality
with the original decision, including its original instance. -/
def fuseObservations? (p inst : Expr) : Elab.Term.TermElabM (Option (Expr × Expr × Expr)) := do
  let names := observationRules p
  if names.isEmpty then return none
  let mut rules : SimpTheorems := {}
  for rule in names do
    rules ← rules.addConst rule (post := false)
  let (result, _) ← simp p (← Simp.mkContext {} #[rules])
  let some h := result.proof? | return none
  let q := result.expr
  let some j ← synthInstance? (mkApp (mkConst ``Decidable) q) | return none
  let eq := mkApp5 (mkConst ``decision_eq) p q inst j h
  -- Audit the rewrite as well as the compiled root. A local instance used
  -- by a simplification lemma may itself depend on extra axioms.
  let name ← EndToEnd.mkAuxLemmaSync [] (← inferType eq) eq
  unless ← Axioms.standardOnly #[name] do return none
  return some (q, j, mkConst name)

end CertiLean.Tactic.Decide
