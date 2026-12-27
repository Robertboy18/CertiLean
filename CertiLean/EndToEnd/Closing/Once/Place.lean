/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Once.Cold

/-!
# Definitions of the lowered file by their places

A premise of the once route asks what `List.lookup` finds at an identifier in the definitions of the
lowered file. The kernel then computes the number of every C name up to that definition. The names
of the file are pairwise distinct (`Closing.Input.definitions_distinct`, from
`Evaluation.DefinedChecks.own`), so the place of the definition in the list is enough: the kernel
compares the pair there with the pair that the premise states.

* `lookup_of_mem`: `List.lookup` finds every pair of a list with distinct first components.
* `Closing.Input.lookup_of_getElem?`, `isSome_lookup_of_getElem?` and `onceReadCheck_of_getElem?`:
  the lookups of a once read in the lowered file from the places of their definitions.
* `OnceStatics.cellsDefinedCheck_of_places`: the check of a table of once cells from the same check
  on the definitions at some places.
-/

@[expose] public section

namespace CertiLean.EndToEnd

/-- `List.lookup` finds every pair of a list with pairwise distinct first components. -/
theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] {entries : List (α × β)} {key : α}
    {value : β} (distinct : (entries.map Prod.fst).Nodup) (member : (key, value) ∈ entries) :
    entries.lookup key = some value := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem member
  refine List.lookup_eq_some_iff.mpr ⟨before, after, rfl, fun entry earlier => ?_⟩
  rw [List.map_append, List.nodup_append] at distinct
  have apart := distinct.2.2 entry.1 (List.mem_map_of_mem earlier) key (by simp)
  simpa using fun same : key = entry.1 => apart same.symm

namespace Closing.Input

variable (input : Input)

/-- The definitions of the lowered file have pairwise distinct names
(`Evaluation.DefinedChecks.own`). -/
theorem definitions_distinct : (input.evaluation.lowered.definitions.map Prod.fst).Nodup := by
  have own := input.checks.own
  rw [List.map_append] at own
  exact (List.nodup_append.mp own).2.1

variable {input}

/-- `List.lookup` finds the definition at the place `place` of the lowered file by its name. -/
theorem lookup_of_getElem? {place : Nat} {identifier : CompCert.V318.Clight.Ident}
    {definition : CompCert.V318.Clight.GlobDef}
    (found : input.evaluation.lowered.definitions[place]? = some (identifier, definition)) :
    input.evaluation.lowered.definitions.lookup identifier = some definition :=
  lookup_of_mem input.definitions_distinct (List.mem_of_getElem? found)

/-- The lowered file defines the name of the definition at its place `place`. -/
theorem isSome_lookup_of_getElem? {place : Nat} {identifier : CompCert.V318.Clight.Ident}
    (found : (input.evaluation.lowered.definitions[place]?).map Prod.fst = some identifier) :
    (input.evaluation.lowered.definitions.lookup identifier).isSome = true := by
  obtain ⟨entry, at_, rfl⟩ := Option.map_eq_some_iff.mp found
  rw [lookup_of_getElem? at_]
  rfl

/-- `onceReadCheck` from its part on the body and the emitter context (`onceNamesCheck`) and the
place `place` of the initializer in the lowered file. -/
theorem onceReadCheck_of_getElem? {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {name : Lean.Name} {once onceCold : String} {slot cell init : CompCert.V318.Clight.Ident}
    {place : Nat}
    (found : (input.evaluation.lowered.definitions[place]?).map Prod.fst = some init)
    (checked : input.onceNamesCheck declaration name once onceCold slot cell init = true) :
    input.onceReadCheck declaration name once onceCold slot cell init = true := by
  rw [onceReadCheck, checked, isSome_lookup_of_getElem? found]
  rfl

end Closing.Input

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics

open CertiLean.EndToEnd

/-- `cellsDefinedCheck` of a list of definitions with distinct names from the same check on the
definitions at the places `places` alone: what `List.lookup` finds among these is what it finds in
the whole list. -/
theorem cellsDefinedCheck_of_places {definitions : List (Clight.Ident × Clight.GlobDef)}
    {cells : List (Lean.Name × Clight.Ident × Clight.Ident)}
    {chunk : Lean.Name → Clight.MemoryChunk} (distinct : (definitions.map Prod.fst).Nodup)
    (places : List Nat)
    (checked :
      cellsDefinedCheck (places.filterMap fun place => definitions[place]?) cells chunk = true) :
    cellsDefinedCheck definitions cells chunk = true := by
  have whole {identifier definition}
      (found : (places.filterMap fun place => definitions[place]?).lookup identifier =
        some definition) : definitions.lookup identifier = some definition := by
    obtain ⟨place, -, at_⟩ := List.mem_filterMap.mp (mem_of_lookup found)
    exact lookup_of_mem distinct (List.mem_of_getElem? at_)
  refine List.all_eq_true.mpr fun entry member => ?_
  have entryChecked := List.all_eq_true.mp checked entry member
  simp only [Bool.and_eq_true] at entryChecked ⊢
  obtain ⟨⟨apart, slot⟩, cell⟩ := entryChecked
  refine ⟨⟨apart, ?_⟩, ?_⟩
  · split at slot
    · rename_i variable_ found
      rw [whole found]
      exact slot
    · cases slot
  · split at cell
    · rename_i variable_ found
      rw [whole found]
      exact cell
    · cases cell

end CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics
