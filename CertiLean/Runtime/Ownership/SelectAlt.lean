/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Impure.Semantics

import all Lean.Compiler.LCNF.Basic

/-!
# The alternative that `selectAlt?` selects

`selectAlt? tag alts` runs the first constructor alternative of tag `tag`, else the default
alternative. These lemmas give the alternative together with that fact about its tag:

* `findCtorBody?_cidx`: the code that `findCtorBody? tag` finds is the code of a constructor
  alternative of tag `tag`.
* `selectAlt?_alt`: the code that `selectAlt? tag` selects is the code of an alternative that is
  the default alternative or a constructor alternative of tag `tag`.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF

/-- A constructor alternative's code that `findCtorBody? tag` finds is the code of a constructor
alternative of tag `tag`. -/
theorem findCtorBody?_cidx {tag : Nat} : ∀ {alts : List (Alt .impure)} {code : Code .impure},
    findCtorBody? tag alts = some code → ∃ info, Alt.ctorAlt info code ∈ alts ∧ info.cidx = tag
  | [], _, h => nomatch h
  | .ctorAlt info _ _ :: alts, code, h => by
      by_cases hit : info.cidx = tag
      · simp only [findCtorBody?, hit, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨info, List.mem_cons_self .., hit⟩
      · simp only [findCtorBody?, hit, ↓reduceIte] at h
        obtain ⟨found, hmem, hc⟩ := findCtorBody?_cidx h
        exact ⟨found, List.mem_cons_of_mem _ hmem, hc⟩
  | .default _ :: alts, code, h => by
      simp only [findCtorBody?] at h
      obtain ⟨found, hmem, hc⟩ := findCtorBody?_cidx h
      exact ⟨found, List.mem_cons_of_mem _ hmem, hc⟩
  | .alt _ _ _ h' :: _, _, _ => nomatch h'

/-- The code that `selectAlt? tag` selects is the code of an alternative that is the default
alternative or a constructor alternative of tag `tag`. -/
theorem selectAlt?_alt {tag : Nat} {alts : List (Alt .impure)} {code : Code .impure}
    (h : selectAlt? tag alts = some code) : ∃ alt ∈ alts, alt.getCode = code ∧
      ∀ info code', alt = .ctorAlt info code' → info.cidx = tag := by
  unfold selectAlt? at h
  split at h
  · next found hfind =>
      cases h
      obtain ⟨info, hmem, hcidx⟩ := findCtorBody?_cidx hfind
      exact ⟨_, hmem, rfl, fun _ _ heq => by cases heq; exact hcidx⟩
  · exact ⟨_, findDefaultBody?_mem h, rfl, fun _ _ heq => nomatch heq⟩

end CertiLean.Source.Ownership.Invariant
