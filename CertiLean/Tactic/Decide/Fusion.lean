/- Released under Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Decision

/-! # Checked simplification of container observations before compilation -/

namespace CertiLean.Tactic.Decide
open Lean Meta

/-- Changing the implementation of a decision preserves its Boolean result
when the two propositions are equal, even for different decision instances. -/
private theorem decision_eq {p q : Prop} [i : Decidable p] [j : Decidable q] (h : p = q) :
    decide q = decide p := by
  exact decide_eq_decide.mpr (iff_of_eq h.symm)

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
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] (← inferType eq) eq
  if let .error _ ← (Certify.auditedAxioms [name]).run then return none
  return some (q, j, mkConst name)

end CertiLean.Tactic.Decide
