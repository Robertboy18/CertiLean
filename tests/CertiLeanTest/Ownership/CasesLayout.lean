/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.CasesLayout

/-!
# Instances of `AltValue.ofLayout`

`optionLayouts` gives the constructors of `Option` in impure LCNF: `none` (tag 0, no field) and
`some` (tag 1, one object field). The tagged value `0` (`box(0)`) has the layout of `none` in
every state (`tagged_layoutAt`), and at a `cases` with the alternatives `none` and a default,
`AltValue.ofLayout` gives `AltValue` at the alternative `none`.
-/

namespace CertiLeanTest.Ownership.CasesLayout

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime
open CertiLean.Source.Ownership.Invariant

/-- The constructor `Option.none` in impure LCNF: tag 0, no field. -/
def noneInfo : CtorInfo := { name := ``Option.none, cidx := 0, size := 0, usize := 0, ssize := 0 }

/-- The constructor `Option.some` in impure LCNF: tag 1, one object field. -/
def someInfo : CtorInfo := { name := ``Option.some, cidx := 1, size := 1, usize := 0, ssize := 0 }

/-- The constructors of `Option` by tag. -/
def optionLayouts : Name → Nat → Option CtorInfo
  | _, 0 => some noneInfo
  | _, 1 => some someInfo
  | _, _ => none

/-- The tagged value `0` has the layout of `Option.none` in every state. -/
theorem tagged_layoutAt (counted : CertiLean.Runtime.State) :
    LayoutAt optionLayouts ``Option counted (.tagged 0) := by
  refine ⟨fun _ h => (nomatch h), fun tag htag => ?_⟩
  simp only [Value.caseTag?, Option.some.injEq] at htag
  subst htag
  refine ⟨noneInfo, rfl, ?_⟩
  rw [ite_eq_right (c := noneInfo.isRef = true) (by decide)]
  exact fun _ h => nomatch h

/-- At `cases` on `Option` with the alternatives `none` and a default, the tagged value `0`
meets `AltValue` at the alternative `none`: the alternatives pass `altsLayout` (by `rfl`) and the
tag of `none` is the case tag of the value. -/
theorem tagged_altValue (counted : CertiLean.Runtime.State) (code code' : Code .impure) :
    AltValue counted (.ctorAlt noneInfo code) (.tagged 0) :=
  AltValue.ofLayout (alts := [.ctorAlt noneInfo code, .default code']) (tagged_layoutAt counted)
    rfl (by simp) rfl fun _ _ _ h => by
      injection h with h1
      rw [← h1]
      rfl

/-- `AltValue.ofLayout_select` at the same `cases`, with distinct codes: the alternative whose
code the tag 0 selects meets `AltValue`. -/
theorem tagged_altValue_select (counted : CertiLean.Runtime.State) (code code' : Code .impure)
    (hne : code ≠ code') : AltValue counted (.ctorAlt noneInfo code) (.tagged 0) := by
  refine AltValue.ofLayout_select (alts := [.ctorAlt noneInfo code, .default code'])
    (tagged_layoutAt counted) rfl ?_ (by simp) rfl rfl
  intro a ha b hb h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact absurd h hne
  · exact absurd h.symm hne
  · rfl


/-- In the state where only `x` is bound, to the tagged value `0`, `x` has the layout of
`Option`: the non-vacuity instance of `LayoutsHold`. -/
theorem tagged_layoutsHold (x : FVarId) :
    LayoutsHold optionLayouts [(x, ``Option)]
      (CertiLean.Runtime.State.empty.write x (.tagged 0)) := by
  intro y typeName value hmem hread
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl⟩ := hmem
  simp [CertiLean.Runtime.State.read_write] at hread
  subst hread
  exact tagged_layoutAt _


/-- `LayoutsHold.kept` at the step that changes nothing (`LayoutsKept.refl`), the non-vacuity
instance of its premises. -/
theorem tagged_layoutsHold_kept (x : FVarId) :
    LayoutsHold optionLayouts [(x, ``Option)]
      (CertiLean.Runtime.State.empty.write x (.tagged 0)) :=
  LayoutsHold.kept (LayoutsKept.refl _) (fun _ _ _ => rfl) (tagged_layoutsHold x)

end CertiLeanTest.Ownership.CasesLayout
