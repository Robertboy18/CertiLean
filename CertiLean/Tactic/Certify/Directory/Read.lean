/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ForeignOp
public import CertiLean.Source.Ownership.ResetEntry

import all Init.Meta.Defs
import all Init.Prelude

/-!
# Directory entries allocated by `lean_io_read_dir`

The directory path is borrowed. Every entry shares this path and stores a
fresh filename. This row covers errors and successes after the first array
push (Lean 4.37.0, io.cpp:1105–1128 and object.cpp:2827–2877). With zero
entries the runtime keeps the persistent array at object.cpp:512–516,
2976–2977. Such a success cannot use a fresh answer.

The row is separate from `foreignCalls`. Its source and C contracts use the
same restriction of the caller's answer relation.
-/

@[expose] public section

namespace CertiLean.Source.Model

open CertiLean.Runtime

namespace Answer

/-- The first component of each entry refers to argument zero. -/
def directoryEntry (file : String) : Answer := .node 0 [.argument 0, .text file] []

/-- A newly allocated array of entries in the order supplied by the system. -/
def directory (capacity : Nat) (files : List String) : Answer :=
  .node 0 [.array capacity (files.map directoryEntry)] []

/-- The loop at io.cpp:1121 retains the original path once per entry. -/
theorem kept_directory (capacity : Nat) (files : List String) :
    (directory capacity files).kept = List.replicate files.length 0 := by
  have kept : allKept (files.map directoryEntry) = List.replicate files.length 0 := by
    induction files with
    | nil => rfl
    | cons file files ih =>
      change [0] ++ allKept (files.map directoryEntry) = _
      rw [ih, List.length_cons, List.replicate_succ]
      rfl
  simp only [directory, Answer.kept, allKept, List.append_nil, kept]

end Answer

namespace DirectoryRead

/-- The declaration supplies both the signature and the ownership of the argument. -/
def row : ForeignCall := (foreign_calls% [System.FilePath.readDir])[0]

/-- The error branch or the array allocated by at least one push. -/
def Fresh (x : Answer) : Prop :=
  (∃ e, x = .node 1 [e] []) ∨ ∃ capacity file rest, x = .directory capacity (file :: rest)

/-- Check the path before admitting a system answer, as in io.cpp:1106. -/
def answers (gives : ForeignAnswers) : ForeignAnswers :=
  { gives with has := fun c inputs x => gives.has c inputs x ∧
      (c.name = row.name → ∀ path, inputs = [.text path] → ForeignCall.OnPath path Fresh x) }

/-- The additional one-row table of fresh directory results. -/
def table (gives : ForeignAnswers) : CallTable Unit := row.table (answers gives)

/-- The supplied answer relation still decides which particular outcomes are possible. -/
theorem has_iff {gives : ForeignAnswers} {path : String} {x : Answer} :
    (answers gives).has row [.text path] x ↔
      gives.has row [.text path] x ∧ ForeignCall.OnPath path Fresh x := by
  refine ⟨fun ⟨given, h⟩ => ⟨given, h rfl _ rfl⟩, fun ⟨given, h⟩ => ⟨given, ?_⟩⟩
  rintro _ _ eq
  cases eq
  exact h

/-- A successful fresh result requires a valid path and at least one entry. -/
theorem success (path : String) (capacity : Nat) (files : List String) :
    ForeignCall.OnPath path Fresh (.directory capacity files) ↔
      path.contains '\x00' = false ∧ files ≠ [] := by
  rw [ForeignCall.OnPath]
  cases nul : path.contains '\x00' with
  | true =>
    simp only [ite_true, Bool.true_eq_false, false_and, iff_false]
    intro eq
    cases eq
  | false =>
    simp only [Bool.false_eq_true, ite_false, true_and]
    constructor
    · rintro (⟨e, h⟩ | ⟨n, file, tail, h⟩) empty
      · cases h
      · subst files
        cases h
    · intro nonempty
      cases files with
      | nil => exact absurd rfl nonempty
      | cons file tail => exact .inr ⟨capacity, file, tail, rfl⟩

/-- The entry layout agrees with the result shape inferred from the extern declaration. -/
theorem shape (capacity : Nat) (files : List String) :
    row.result.Has row.strings (.directory capacity files) := by
  refine .inl ⟨_, _, rfl, ⟨_, _, rfl,
    ⟨capacity, files.map Answer.directoryEntry, rfl, (fun _ h => nomatch h), ?_⟩, rfl⟩, rfl⟩
  intro entry member
  obtain ⟨file, _, rfl⟩ := List.mem_map.mp member
  exact ⟨_, _, rfl, ⟨_, _, rfl, .inr ⟨0, .head _, rfl⟩, _, _, rfl, .inl ⟨file, rfl⟩, rfl⟩, rfl⟩

/-- Any supplied fitting nonempty result has a step, with one increment per entry. -/
theorem read {gives : ForeignAnswers} {s : State} {v world : Value} {path : String}
    {capacity : Nat} {files : List String} (held : StringAt s path v) (plain : path.contains '\x00' = false)
    (nonempty : files ≠ []) (given : gives.has row [.text path] (.directory capacity files))
    (fits : (Answer.directory capacity files).Fits) :
    ∃ u, Increments (List.replicate files.length v) s u ∧
      let result := (Answer.directory capacity files).run [v] u
      (table gives).Step () [v, world] s result.1 result.2 := by
  have live : CertiLean.Source.Ownership.Invariant.PresentValue s v := by
    obtain ⟨a, o, _, _, _, rfl, found, _⟩ := held
    exact Option.isSome_iff_exists.mpr ⟨o, found⟩
  obtain ⟨u, counts⟩ := CertiLean.Source.Ownership.Invariant.Increments.exists_of_presentValues
    (values := List.replicate files.length v) fun _ h => (List.eq_of_mem_replicate h).symm ▸ live
  refine ⟨u, counts, [v], [.text path], .directory capacity files, u, u, u,
    ⟨v, [world], rfl, [], .text path, [], rfl, rfl, ⟨.inl ⟨path, rfl⟩, held⟩, world, [], rfl, rfl, rfl, rfl⟩,
    shape _ _, ⟨has_iff.mpr ⟨given, (success ..).mpr ⟨plain, nonempty⟩⟩, trivial⟩, fits, ?_, rfl, .done, rfl⟩
  rw [Answer.kept_directory, List.map_replicate]
  exact counts

end DirectoryRead

end CertiLean.Source.Model
