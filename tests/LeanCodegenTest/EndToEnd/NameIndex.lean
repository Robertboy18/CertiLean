/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.Compiler.LCNF.Basic
import LeanCodegen.EndToEnd.NameIndex
import LeanCodegen.EndToEnd.Examples

/-!
# Names as indices into one table

The checks of `Closing.Input.check` (`lexicalCheckBody`, `functionCheck`) and of
`EntryCheck.check` (`typeCheck`, `runCheck`) compare LCNF names and `FVarId`s with `Name.beq`,
which compares the `String` components of the names (`_uniq` in every `FVarId`). This module is
the string-free form of those comparisons: one table of names, the index of a name in it
(`List.idxOf?` of Lean core, no new definition), and the facts that let a check compare indices
(`Nat`) in place of names once the table is checked (its names are distinct, `List.Nodup`, and
contain the checked names, `List.all` over `List.contains`):

* `index_get` and `index_of_get`: the round trip between an entry and its index (the second in a
  table without duplicates);
* `index_inj`: two entries with the same index are equal;
* `index_beq`: for entries of the table, comparing their indices is comparing the entries;
* `contains_index`: for entries of the table, `List.contains` over indices is `List.contains` over
  the entries;
* `nodup_index`: for entries of the table, the indices have no duplicate exactly when the entries
  have none (the property `natNodupCheck` checks in `namesCheck` and `localNamesCheck`);
* `contains_fvarIndex`: `contains_index` at the names of `FVarId`s (the operation of
  `lexicalCheckBody`, `bound.contains fvarId`);
* `fvarIndex_eq`: for `FVarId`s whose names are in the table, equal indices are equal names (the
  test `candidate.name = fvarId.name` of `State.write`, a branch on it by `ite_congr`).

Every statement is over every type with a lawful `BEq` (or every `FVarId` list) and every table; no
premise; the instances at the end are one table of three `FVarId` names.

The last section tests `LeanCodegen.EndToEnd.NameIndex`, the distinctness checks of
`Closing.Input.check` over the names themselves (no number): `natNodupCheck_map_eq_decide` at a
list, `stringNat_injective` at two C names, and `Closing.Input.checkWithoutNumbers` at the
closing input of `answer` (`LeanCodegen.EndToEnd.Examples.answer.codegen.input`) and the
straight-line fragment, by `decide +kernel` and by `checkWithoutNumbers_eq`.
-/

namespace LeanCodegenTest.EndToEnd.NameIndex

open Lean

variable {α : Type} [BEq α] [LawfulBEq α]

/-- **Round trip from an entry (every table).** The entry of `table` at the index of `a` is `a`. -/
theorem index_get {table : List α} {a : α} {i : Nat} (found : table.idxOf? a = some i) :
    table[i]? = some a := by
  obtain ⟨bound, entry, _⟩ := List.idxOf?_eq_some_iff.mp found
  simp [List.getElem?_eq_getElem bound, entry]

/-- **Round trip from an index (every table without duplicates).** In a table without
duplicates, the index of the entry at `i` is `i`. -/
theorem index_of_get : ∀ {table : List α} {a : α} {i : Nat},
    table.Nodup → table[i]? = some a → table.idxOf? a = some i
  | [], _, _, _, found => by simp at found
  | entry :: table, a, 0, _, found => by
      simp at found
      subst found
      simp [List.idxOf?_cons]
  | entry :: table, a, i + 1, distinct, found => by
      simp at found
      have differ : entry ≠ a := by
        intro same
        subst same
        exact (List.nodup_cons.mp distinct).1 (List.mem_of_getElem? found)
      simp [List.idxOf?_cons, beq_false_of_ne differ,
        index_of_get (List.nodup_cons.mp distinct).2 found]

/-- **Injectivity (every table).** Two entries with the same index in `table` are equal. -/
theorem index_inj {table : List α} {a b : α} {i : Nat} (ha : table.idxOf? a = some i)
    (hb : table.idxOf? b = some i) : a = b :=
  Option.some.inj ((index_get ha).symm.trans (index_get hb))

/-- **Comparison by index (every table).** For two entries of `table`, comparing their indices is
comparing the entries. -/
theorem index_beq {table : List α} {a b : α} (ha : a ∈ table) (hb : b ∈ table) :
    (table.idxOf? a == table.idxOf? b) = (a == b) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr ha)
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hb)
  rw [hi, hj]
  by_cases same : i = j
  · subst same
    cases index_inj hi hj
    simp
  · have differ : a ≠ b := by
      intro equal
      subst equal
      exact same (Option.some.inj (hi.symm.trans hj))
    rw [beq_false_of_ne differ]
    simp [same]

/-- **Membership by index (every table).** For entries of `table`, `List.contains` over their
indices is `List.contains` over the entries. -/
theorem contains_index {table : List α} {a : α} :
    ∀ {bound : List α}, (∀ x ∈ bound, x ∈ table) → a ∈ table →
      (bound.map table.idxOf?).contains (table.idxOf? a) = bound.contains a
  | [], _, _ => rfl
  | x :: bound, inTable, member => by
      simp only [List.map_cons, List.contains_cons,
        contains_index (bound := bound) (fun y hy => inTable y (by simp [hy])) member,
        index_beq member (inTable x (by simp))]

/-- **Distinctness by index (every table).** For entries of `table`, their indices have no
duplicate exactly when the entries have none. -/
theorem nodup_index {table names : List α} (inTable : ∀ x ∈ names, x ∈ table) :
    (names.map table.idxOf?).Nodup ↔ names.Nodup := by
  constructor
  · exact List.Pairwise.of_map _ fun _ _ differ equal => differ (by rw [equal])
  · intro distinct
    refine List.pairwise_map.2 (distinct.imp_of_mem ?_)
    intro a b ha hb differ equal
    have same := index_beq (inTable a ha) (inTable b hb)
    rw [equal] at same
    exact differ (eq_of_beq (by simpa using same.symm))

/-- The index in `table` of the name of a free variable. -/
def fvarIndex (table : List Name) (fvarId : FVarId) : Option Nat := table.idxOf? fvarId.name

/-- `List.contains` over free variables is `List.contains` over their names. -/
theorem contains_names {fvarId : FVarId} :
    ∀ {bound : List FVarId}, bound.contains fvarId = (bound.map (·.name)).contains fvarId.name
  | [] => rfl
  | x :: bound => by
      simp only [List.map_cons, List.contains_cons, contains_names (bound := bound)]
      cases fvarId
      cases x
      rfl

/-- **Membership of free variables by index (every table).** For free variables whose names are
in `table`, `List.contains` over their indices is `List.contains` over the free variables (the
test `bound.contains fvarId` of `lexicalCheckBody`). -/
theorem contains_fvarIndex {table : List Name} {fvarId : FVarId} {bound : List FVarId}
    (inTable : ∀ x ∈ bound, x.name ∈ table) (member : fvarId.name ∈ table) :
    (bound.map (fvarIndex table)).contains (fvarIndex table fvarId) = bound.contains fvarId := by
  rw [contains_names, ← contains_index (table := table) (by simpa using inTable) member]
  simp [fvarIndex, Function.comp_def]

/-- **Equality of free variables' names by index (every table).** For free variables whose
names are in `table`, their indices are equal exactly when their names are (the test
`candidate.name = fvarId.name` of `State.write`). -/
theorem fvarIndex_eq {table : List Name} {x y : FVarId} (hx : x.name ∈ table)
    (hy : y.name ∈ table) : fvarIndex table x = fvarIndex table y ↔ x.name = y.name := by
  have same := index_beq hx hy
  constructor
  · intro equal
    unfold fvarIndex at equal
    rw [equal, beq_self_eq_true] at same
    exact eq_of_beq same.symm
  · intro equal
    simp [fvarIndex, equal]

/-! ## A concrete instance: the `FVarId`s `_uniq.1`, `_uniq.2`, `_uniq.3` -/

/-- A table of three LCNF free-variable names. -/
def sample : List Name := [.num `_uniq 1, .num `_uniq 2, .num `_uniq 3]

/-- The free variables `_uniq.1` and `_uniq.3`. -/
def sampleBound : List FVarId := [⟨.num `_uniq 1⟩, ⟨.num `_uniq 3⟩]

example : sample.Nodup := by decide

example : sampleBound.map (fvarIndex sample) = [some 0, some 2] := by decide

/-- `contains_fvarIndex` at `sample` and `sampleBound`, its hypotheses discharged by the table
check (`List.all` over `List.contains`, by `decide`): the index form of
`sampleBound.contains _uniq.3`. -/
example : (sampleBound.map (fvarIndex sample)).contains (fvarIndex sample ⟨.num `_uniq 3⟩) =
    sampleBound.contains ⟨.num `_uniq 3⟩ :=
  contains_fvarIndex
    (fun x member => List.contains_iff_mem.mp
      (List.all_eq_true.mp (show (sampleBound.map (·.name)).all sample.contains = true by decide)
        x.name (List.mem_map_of_mem member)))
    (by decide)

/-- `fvarIndex_eq` at `sample`: `State.write`'s branch at `_uniq.1` and `_uniq.3` by index. -/
example : (if fvarIndex sample ⟨.num `_uniq 1⟩ = fvarIndex sample ⟨.num `_uniq 3⟩ then 1 else 0) =
    (if (⟨.num `_uniq 1⟩ : FVarId).name = (⟨.num `_uniq 3⟩ : FVarId).name then 1 else 0) :=
  ite_congr (propext (fvarIndex_eq (x := ⟨.num `_uniq 1⟩) (y := ⟨.num `_uniq 3⟩) (by decide)
    (by decide))) (fun _ => rfl) (fun _ => rfl)

/-- `nodup_index` at `sample` and the names of `sampleBound`. -/
example : ((sampleBound.map (·.name)).map sample.idxOf?).Nodup :=
  (nodup_index (fun x member => List.contains_iff_mem.mp
    (List.all_eq_true.mp (show (sampleBound.map (·.name)).all sample.contains = true by decide)
      x member))).2 (by decide)

/--
info: 'LeanCodegenTest.EndToEnd.NameIndex.contains_fvarIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms contains_fvarIndex

/--
info: 'LeanCodegenTest.EndToEnd.NameIndex.nodup_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nodup_index

/--
info: 'LeanCodegenTest.EndToEnd.NameIndex.fvarIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fvarIndex_eq

/--
info: 'LeanCodegenTest.EndToEnd.NameIndex.index_of_get' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms index_of_get

/-! ## The distinctness checks without numbers (`LeanCodegen.EndToEnd.NameIndex`) -/

section WithoutNumbers

open LeanCodegen.EndToEnd
open LeanCodegen.EndToEnd.NameIndex

/-- `natNodupCheck_map_eq_decide` at `Nat.succ` and `[3, 1, 2]`: both sides are `true`. -/
example : natNodupCheck ([3, 1, 2].map Nat.succ) = decide ([3, 1, 2] : List Nat).Nodup :=
  natNodupCheck_map_eq_decide (fun _ _ same => Nat.succ.inj same) _

example : natNodupCheck ([3, 1, 2].map Nat.succ) = true := by decide

/-- `natNodupCheck_map_eq_decide` at a list with a repeated member: both sides are `false`. -/
example : natNodupCheck ([3, 1, 3].map Nat.succ) = false := by
  rw [natNodupCheck_map_eq_decide (fun _ _ same => Nat.succ.inj same)]
  decide

/-- `stringNat_injective` at the C names `x_1` and `x_2`. -/
example : Closing.stringNat "x_1" ≠ Closing.stringNat "x_2" :=
  fun same => absurd (stringNat_injective same) (by decide)

/-- The check without numbers holds at the closing input of `answer` and the straight-line
fragment, the fragment of `answer`'s entry certificates (computed by the kernel). -/
example : Examples.answer.codegen.input.checkWithoutNumbers .straightLine = true := by
  decide +kernel

/-- `checkWithoutNumbers_eq` at the closing input of `answer`: the closing check of
`answer_inputCheck`. -/
example : Examples.answer.codegen.input.check .straightLine = true := by
  rw [← Closing.Input.checkWithoutNumbers_eq]
  decide +kernel

/-- `namesCheck_eq` and `localNamesCheck_eq` at the closing input of `answer`. -/
example :
    Examples.answer.codegen.input.namesCheck = true ∧
      Examples.answer.codegen.input.localNamesCheck = true := by
  rw [namesCheck_eq, localNamesCheck_eq]
  exact ⟨by decide +kernel, by decide +kernel⟩

/--
info: 'LeanCodegen.EndToEnd.Closing.Input.checkWithoutNumbers_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Closing.Input.checkWithoutNumbers_eq

/--
info: 'LeanCodegen.EndToEnd.NameIndex.stringNat_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms stringNat_injective

end WithoutNumbers

end LeanCodegenTest.EndToEnd.NameIndex
