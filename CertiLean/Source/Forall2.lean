/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

@[expose] public section

/-!
# Lists related elementwise

`List.Forall₂ R as bs`: the lists `as` and `bs` have the same length and `R` relates the entries
at each position. The source steps of the exported runtime functions (`Source.Claim.NatCall`)
relate their argument values to numbers by it, and the entry of a generated function
(`EndToEnd.ParameterEntry`) its parameters to their C targets.

* `List.Forall₂.unique`: when `R` relates each entry to at most one entry, `Forall₂ R` relates
  each list to at most one list.
* `List.Forall₂.length_eq`, `.append`, `.reverse`: related lists have the same length, and stay
  related one behind the other and read from the end.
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

/-- Lists that are related elementwise have the same length. -/
theorem List.Forall₂.length_eq {α β : Type _} {R : α → β → Prop} {as : List α} {bs : List β}
    (all : List.Forall₂ R as bs) : as.length = bs.length := by
  induction all with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

/-- Two pairs of lists that are related elementwise, one behind the other. -/
theorem List.Forall₂.append {α β : Type _} {R : α → β → Prop} {as as' : List α}
    {bs bs' : List β} (first : List.Forall₂ R as bs) (second : List.Forall₂ R as' bs') :
    List.Forall₂ R (as ++ as') (bs ++ bs') := by
  induction first with
  | nil => exact second
  | cons head _ ih => exact .cons head ih

/-- Lists that are related elementwise, read from the end. -/
theorem List.Forall₂.reverse {α β : Type _} {R : α → β → Prop} {as : List α}
    {bs : List β} (all : List.Forall₂ R as bs) : List.Forall₂ R as.reverse bs.reverse := by
  induction all with
  | nil => exact .nil
  | cons head _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact ih.append (.cons head .nil)

end CertiLean
