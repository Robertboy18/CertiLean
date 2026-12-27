/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Clight

/-!
# Duplicate-free identifier lists, decided on natural numbers

CompCert identifiers are binary `positive`s (`Clight.Positive`), whose derived `DecidableEq`
compares two identifiers constructor by constructor. The kernel spends tens of seconds deciding
`List.Nodup` of the hundred or so global names of an assembled program that way, because
`LP64ClightContext.sourceIdentifier` encodes each byte in eight bits and most names share long
runs of equal bits. `Clight.Positive.nodup_of_map_toNat` reduces the question to the
natural-number values of the identifiers, which the kernel computes once per identifier and
compares with its built-in arithmetic. The tactic `identifiers_nodup` closes a goal
`names.Nodup` for a closed list `names` of identifiers this way, by `decide +kernel`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Clight

/-- A list of identifiers is duplicate-free when the list of their natural-number values is. -/
theorem Positive.nodup_of_map_toNat {names : List Positive}
    (distinct : (names.map Positive.toNat).Nodup) : names.Nodup :=
  List.Pairwise.of_map Positive.toNat
    (fun _ _ different equal => different (congrArg Positive.toNat equal)) distinct

/--
`identifiers_nodup` proves `names.Nodup` for a closed list `names` of CompCert identifiers: it
applies `Positive.nodup_of_map_toNat` and decides the duplicate-freedom of the natural-number
values with `decide +kernel`.
-/
macro "identifiers_nodup" : tactic =>
  `(tactic| (apply CertiLean.CompCert.V318.Clight.Positive.nodup_of_map_toNat; decide +kernel))

end CertiLean.CompCert.V318.Clight
