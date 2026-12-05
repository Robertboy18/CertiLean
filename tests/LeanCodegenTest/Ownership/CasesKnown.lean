/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Ownership.CasesKnown
import LeanCodegenTest.Ownership.Invariant

/-!
# Instances of `Values.cases` without the premise `AltValue`

The states are those of `tests/LeanCodegenTest/Ownership/Invariant.lean`: in `twoCell` the
parameter `p` reads `.heap 0`, where `outerCell` (tag 0, one object field) lies; in `oneCell` it
reads `.heap 0`, where `cell` (tag 0, no field) lies. `C` (`wrapInfo`) has index 0 and one object
field.

Positive instances:

* `twoCell_values_cases_twice`: after `cases p` in the alternative of `C` (`twoCell_values_cases`,
  with `AltValue`), the record of `p` knows `C`, and `Values.cases_of_ctor` gives `Values` for a
  second `cases p` in the alternative of `C` with no premise.
* `ownedP_values_cases_default`: `Values.cases_default` for `cases p` in a default alternative.
* `tagged_values_cases_scalar`: `Values.cases_of_scalar` for a scalar `p` that reads `.tagged 1`.
* `twoCell_caseTag?_eq`: `CtorAt.caseTag?_eq` on the record of `twoCell_values_cases_twice`.

Negative instance:

* `oneCell_cases_selects`, `oneCell_not_values_cases`: on `oneCell` the counted run of
  `cases p | C => code` selects the alternative of `C`, since `cell` has tag 0, but `Values`
  fails for `refineAlt` in that alternative, since `cell` has no object field. The run alone does
  not give `AltValue`.
-/

namespace LeanCodegenTest.Ownership.CasesKnown

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.Runtime LeanCodegen.Source.Ownership
open LeanCodegen.Source.Ownership.Invariant
open LeanCodegen.EndToEnd
open LeanCodegenTest.Ownership.Invariant

variable {byteOrder : ByteOrder}

/-- The record of `p` after `cases p` in the alternative of `C` from `ownedP`. -/
theorem refineAlt_ownedP_get (code : Code .impure) :
    (refineAlt ownedP (uniqFVarId 1) (.ctorAlt wrapInfo code)).get? (uniqFVarId 1) =
      some { kind := .owned 1, definite := true, ctor? := some wrapInfo } :=
  rfl

/-- A second `cases p` in the alternative of `C` after `twoCell_values_cases`: the record of `p`
knows `C`, and `Values.cases_of_ctor` gives `Values` with no premise. -/
theorem twoCell_values_cases_twice (code code' : Code .impure) :
    Values byteOrder
      (refineAlt (refineAlt ownedP (uniqFVarId 1) (.ctorAlt wrapInfo code)) (uniqFVarId 1)
        (.ctorAlt wrapInfo code')) twoCell twoCell :=
  (twoCell_values_cases code).cases_of_ctor (refineAlt_ownedP_get code) rfl rfl code'

/-- `cases p` in a default alternative from `ownedP`, on every pair of states. -/
theorem ownedP_values_cases_default (logical counted : Runtime.State) (code : Code .impure) :
    Values byteOrder (refineAlt ownedP (uniqFVarId 1) (.default code)) logical counted :=
  (ownedP_values logical counted).cases_default (uniqFVarId 1) code

/-- `p` of kind `scalar`. -/
def scalarP : LeanCodegen.Source.Ownership.State := [(uniqFVarId 1, { kind := .scalar })]

/-- `p` reads `.tagged 1`, with an empty heap. -/
def taggedState : Runtime.State where
  locals := fun fvarId => if fvarId.name = (uniqFVarId 1).name then some (.tagged 1) else none
  heap := fun _ => none
  next := 0

/-- `Values` for `scalarP` on `taggedState`: the tagged value is persistent. -/
theorem taggedState_values : Values byteOrder scalarP taggedState taggedState := by
  intro entry hmem value hread
  simp only [scalarP, List.mem_singleton] at hmem
  subst hmem
  simp only [taggedState, State.read, ↓reduceIte, Option.some.injEq] at hread
  subst hread
  exact ⟨fun _ _ hvalue => (by cases hvalue), fun _ _ hf => (by cases hf),
    fun _ hc => (by cases hc), fun _ _ hs => (by cases hs)⟩

/-- `cases p` for the scalar `p` in every alternative: `Values.cases_of_scalar`. -/
theorem tagged_values_cases_scalar (alt : Alt .impure) :
    Values byteOrder (refineAlt scalarP (uniqFVarId 1) alt) taggedState taggedState :=
  taggedState_values.cases_of_scalar (var := { kind := .scalar })
    (by simp [scalarP, LeanCodegen.Source.Ownership.State.get?]) rfl alt

/-- In `twoCell`, `.heap 0` has the case tag of `C`, from the record of
`twoCell_values_cases_twice`. -/
theorem twoCell_caseTag?_eq (code : Code .impure) {tag : Nat}
    (htag : Runtime.Value.caseTag? (.heap 0) twoCell = some tag) : tag = wrapInfo.cidx := by
  have h := twoCell_values_cases (byteOrder := .little) code
  have hvar := h (uniqFVarId 1, { kind := .owned 1, definite := true, ctor? := some wrapInfo })
    (mem_of_get? (refineAlt_ownedP_get code)) (.heap 0) (by simp [twoCell, State.read])
  exact (hvar.ctor wrapInfo rfl rfl).caseTag?_eq htag

/-- On `oneCell`, `.heap 0` has the case tag 0, and `cases p | C => code` selects `code`. -/
theorem oneCell_cases_selects (code : Code .impure) :
    Runtime.Value.caseTag? (.heap 0) oneCell = some 0 ∧
      selectAlt? 0 [.ctorAlt wrapInfo code] = some code :=
  ⟨rfl, rfl⟩

/-- On `oneCell`, `Values` fails after `cases p` in the alternative of `C`: `refineAlt` records
`C` for `p`, but `cell` at `.heap 0` has no object field. -/
theorem oneCell_not_values_cases (code : Code .impure) :
    ¬ Values byteOrder (refineAlt ownedP (uniqFVarId 1) (.ctorAlt wrapInfo code))
        oneCell oneCell := by
  intro h
  have hvar := h (uniqFVarId 1, { kind := .owned 1, definite := true, ctor? := some wrapInfo })
    (mem_of_get? (refineAlt_ownedP_get code)) (.heap 0) (by simp [oneCell, State.read])
  obtain ⟨address, haddress, -, hobject⟩ := hvar.ctor wrapInfo rfl rfl
  cases haddress
  obtain ⟨-, objectFields, usizeFields, scalarBytes, hpayload, hlength, -⟩ := hobject cell rfl
  cases hpayload
  cases hlength

end LeanCodegenTest.Ownership.CasesKnown
