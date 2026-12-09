/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
This file adapts `normalizeSwitch` and `compileSwitch` of CompCert4Lean's Prototype/RuntimeHelpers.lean (commit
0aeaf3278af8), which include the switch compilation of CompCert's common/Switchaux.ml and the heuristics of
backend/Selectionaux.ml, Copyright Institut National de Recherche en Informatique et en Automatique (INRIA).
CompCert4Lean's LICENSE keeps CompCert's terms for those adaptations, so this file is distributed under the INRIA
Non-Commercial License Agreement for the CompCert verified compiler, for educational, research or evaluation use only;
see the repository's LICENSES/LicenseRef-INRIA-NC-CompCert.txt and NOTICE.
Authors: Robert Joseph George
-/
import CompCert4Lean.Prototype.RuntimeHelpers

/-!
# CompCert4Lean's switch compilation, in a form the kernel evaluates

`Prototype.compileSwitch` keeps the keys it has seen in a hash set and the targets of a jump table in a hash map,
which the kernel does not evaluate. `switch` is the same compilation with both kept in lists, and
`compileSwitch_eq` proves the two equal for every table. `Entry` derives its kernel variant from it.
-/

namespace CertiLean.Entry

open CompCert4Lean.Common.Switch CompCert4Lean.Foundation.Numbers.Rocq.Coq in
/-- `Prototype.normalizeSwitch` with the keys seen kept in a list instead of a hash set: the cases
of the first occurrence of each key, in reverse order (all tables). The kernel evaluates it. -/
def normalized (cases : table) : table :=
  (cases.foldl (fun (state : List Int × table) (key, target) =>
    if state.1.contains (intOfZ key) then state
    else (intOfZ key :: state.1, (key, target) :: state.2)) ([], [])).2

open CompCert4Lean.Common.Switch CompCert4Lean.Foundation.Numbers.Rocq.Coq in
/-- The fold of `Prototype.normalizeSwitch` and that of `normalized` give the same cases from
states whose sets of keys agree (all tables and states). -/
theorem foldl_normalized (rest : table) (s : Std.HashSet Int) (l : List Int) (acc : table)
    (h : ∀ k, s.contains k = l.contains k) :
    (rest.foldl (fun (state : Std.HashSet Int × table) (key, target) =>
      if state.1.contains (intOfZ key) then state
      else (state.1.insert (intOfZ key), (key, target) :: state.2)) (s, acc)).2 =
    (rest.foldl (fun (state : List Int × table) (key, target) =>
      if state.1.contains (intOfZ key) then state
      else (intOfZ key :: state.1, (key, target) :: state.2)) (l, acc)).2 := by
  induction rest generalizing s l acc with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨key, target⟩ := c
    simp only [List.foldl_cons, h]
    split
    · exact ih s l acc h
    · exact ih _ _ _ fun k => by
        rw [Std.HashSet.contains_insert, List.contains_cons, h, BEq.comm]

/-- `Prototype.normalizeSwitch` is `normalized` (all tables). -/
theorem normalizeSwitch_eq : CompCert4Lean.Prototype.normalizeSwitch = normalized :=
  funext fun cases => foldl_normalized cases {} [] [] fun k => by
    rw [Std.HashSet.contains_empty]; rfl

open CompCert4Lean.Common.Switch CompCert4Lean.Foundation.Numbers.Rocq.Coq in
/-- The target of the last case of `cases` whose key is `k`, if any (all tables). The kernel
evaluates it. -/
def lookup (cases : table) (k : Int) : Option Nat :=
  (cases.reverse.find? fun c => decide (intOfZ c.1 = k)).map (·.2)

open CompCert4Lean.Common.Switch CompCert4Lean.Foundation.Numbers.Rocq.Coq in
/-- The hash map that inserts the cases of `cases` into `m` in order maps `k` to `lookup cases k`,
or to the value of `m` at `k` if no case has the key `k` (all tables, maps and lawful instances). -/
theorem get?_foldl {_ : BEq Int} [LawfulBEq Int] {_ : Hashable Int} (cases : table)
    (m : Std.HashMap Int Nat) (k : Int) :
    (cases.foldl (fun t c => t.insert (intOfZ c.1) c.2) m)[k]? = (lookup cases k).or m[k]? := by
  induction cases generalizing m with
  | nil => simp [lookup]
  | cons c rest ih =>
    simp only [List.foldl_cons, ih, lookup, List.reverse_cons, List.find?_append,
      Std.HashMap.getElem?_insert]
    cases (rest.reverse.find? fun c => decide (intOfZ c.1 = k)) <;> by_cases hk : intOfZ c.1 = k <;>
      simp [hk]

open CompCert4Lean.Common.Switch CompCert4Lean.Foundation.Numbers.Rocq.Coq in
/-- `Prototype.compileSwitch` with the normalization `norm` of the table and the lookup `look` of
the targets of a jump table as parameters. -/
def switchBy (norm : table → table) (look : table → Int → Option Nat) (modulus : Z)
    (default : Nat) (cases : table) : comptree :=
  let cases := (norm cases).mergeSort (fun left right => intOfZ left.1 ≤ intOfZ right.1)
  match cases.head?, cases.getLast? with
  | some (minimum, _), some (maximum, _) =>
      let span := intOfZ maximum - intOfZ minimum
      if cases.length ≥ 7 && span ≥ 0 && 8 + span ≤ 4 * (cases.length : Int) &&
          span < (2 : Int)^54 - 1 then
        .CTjumptable minimum (zOfInt (span + 1))
          ((List.range (span.toNat + 1)).map (fun index =>
            (look cases (intOfZ minimum + (index : Nat))).getD default)) (.CTaction default)
      else CompCert4Lean.Prototype.switchTree cases.length default cases 0 (intOfZ modulus)
  | _, _ => .CTaction default

open CompCert4Lean.Common.Switch CompCert4Lean.Foundation.Numbers.Rocq.Coq in
/-- `Prototype.compileSwitch` is `switchBy` at `Prototype.normalizeSwitch` and the lookup in the
hash map of the cases, by definition. -/
theorem compileSwitch_by : CompCert4Lean.Prototype.compileSwitch =
    switchBy CompCert4Lean.Prototype.normalizeSwitch (fun cases k =>
      (cases.foldl (fun (targets : Std.HashMap Int Nat) (key, target) =>
        targets.insert (intOfZ key) target) {}).get? k) := rfl

open CompCert4Lean.Common.Switch CompCert4Lean.Foundation.Numbers.Rocq.Coq in
/-- `Prototype.compileSwitch` with the keys seen kept in a list (`normalized`) and the targets of a
jump table read from the list of cases (`lookup`). -/
def switch : Z → Nat → table → comptree := switchBy normalized lookup

/-- `Prototype.compileSwitch` is `switch` (all tables). -/
theorem compileSwitch_eq : CompCert4Lean.Prototype.compileSwitch = switch := by
  rw [compileSwitch_by, switch, normalizeSwitch_eq]
  congr 1
  funext cases k
  rw [Std.HashMap.get?_eq_getElem?]
  exact (get?_foldl cases {} k).trans (by simp)

end CertiLean.Entry
