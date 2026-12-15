/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Lists related elementwise

`List.Forall₂ R as bs`: the lists `as` and `bs` have the same length and `R` relates the entries
at each position. The source steps of the exported runtime functions (`Source.Claim.NatCall`)
relate their argument values to numbers by it, and the entry of a generated function
(`EndToEnd.ParameterEntry`) its parameters to their C targets.

* `List.Forall₂.unique`: when `R` relates each entry to at most one entry, `Forall₂ R` relates
  each list to at most one list.
-/

namespace CertiLean

/-- `List.Forall₂ R as bs`: the lists have the same length and are related by `R` elementwise. -/
inductive List.Forall₂ {α β : Type _} (R : α → β → Prop) : List α → List β → Prop where
  | nil : List.Forall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → List.Forall₂ R as bs → List.Forall₂ R (a :: as) (b :: bs)

/-- A relation that relates each entry to at most one entry relates each list to at most one
list, elementwise. -/
theorem List.Forall₂.unique {α β : Type _} {R : α → β → Prop}
    (functional : ∀ {a b b'}, R a b → R a b' → b = b') {as : List α} {bs bs' : List β}
    (related : List.Forall₂ R as bs) (related' : List.Forall₂ R as bs') : bs = bs' := by
  induction related generalizing bs' with
  | nil => cases related'; rfl
  | cons head _ tail =>
    cases related' with
    | cons head' tail' => rw [functional head head', tail tail']

end CertiLean
