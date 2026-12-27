/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.BorrowPrefix

import all Lean.Compiler.LCNF.Basic

/-! # Bounds on switches selected in a self-tail loop -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean

mutual

/-- Follow the loop's straight prefixes. Check tag bounds at switches on
tracked paths. Other switches, including those on closure results, already
have a tag proof but may contain further tracked switches. -/
def narrowSwitches (spines : List (FVarId × List Nat)) : Code .impure → Bool
  | .cases (.mk _ _ x alts) => narrowArms spines (spines.any (·.1 == x)) alts
  | .let _ next => narrowSwitches spines next
  | .inc _ _ _ _ next => narrowSwitches spines next
  | .dec _ _ _ _ _ next => narrowSwitches spines next
  | _ => true

/-- Check a set of arms. -/
def narrowArms (spines : List (FVarId × List Nat)) (tracked : Bool) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => narrowList spines tracked alts

/-- Check the tags and the nested switches of a list of arms. -/
def narrowList (spines : List (FVarId × List Nat)) (tracked : Bool) : List (Alt .impure) → Bool
  | [] => true
  | a :: as => narrowArm spines tracked a && narrowList spines tracked as

/-- With no default arm, taking a branch determines the full source tag. -/
def narrowArm (spines : List (FVarId × List Nat)) (tracked : Bool) : Alt .impure → Bool
  | .ctorAlt info body _ => (!tracked || decide (info.cidx < 256)) && narrowSwitches spines body
  | .default body => !tracked && narrowSwitches spines body
  | .alt _ _ _ impossible => nomatch impossible

end

variable {spines : List (FVarId × List Nat)}

/-- An arm selected by a checked switch has an eight-bit tag. -/
theorem narrowList.bound {as : List (Alt .impure)}
    {x is} (member : (x, is) ∈ spines)
    (ok : narrowList spines (spines.any (·.1 == x)) as = true) (t body) (selected : selectAlt? t as = some body) :
    t < 256 := by
  have tracked : spines.any (·.1 == x) = true :=
    List.any_eq_true.mpr ⟨_, member, beq_self_eq_true _⟩
  rw [tracked] at ok
  induction as with
  | nil => cases selected
  | cons a as ih =>
    obtain ⟨h, rest⟩ := Bool.and_eq_true_iff.mp ok
    cases a with
    | alt _ _ _ impossible => cases impossible
    | default => cases h
    | ctorAlt info code =>
      by_cases eq : info.cidx = t
      · subst t
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      · apply ih rest
        simpa only [selectAlt?, findCtorBody?, findDefaultBody?, eq, ↓reduceIte] using selected

/-- A nested switch in any checked arm also passes. -/
theorem narrowList.arm {as : List (Alt .impure)}
    {tracked : Bool} (ok : narrowList spines tracked as = true) {a} (mem : a ∈ as) : narrowSwitches spines a.getCode = true := by
  induction as with
  | nil => cases mem
  | cons hd as ih =>
    obtain ⟨h, rest⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp mem with rfl | mem
    · cases a with
      | alt _ _ _ impossible => cases impossible
      | default => exact (Bool.and_eq_true_iff.mp h).2
      | ctorAlt => exact (Bool.and_eq_true_iff.mp h).2
    · exact ih rest mem

/-- Removing a straight prefix preserves the switch check. -/
theorem BorrowPrefix.narrow
    {header program runtime ids primitives callee applies kinded tagged shared fo fb final
       owned borrowed links body}
    (path : BorrowPrefix header program runtime ids primitives callee applies kinded spines
      tagged shared fo fb final owned borrowed links body)
    (ok : narrowSwitches spines body = true) : narrowSwitches spines final = true := by
  induction path <;> first | assumption | rename_i ih; exact ih ok

end CertiLean.CompCert.V318.Concrete.Runtime
