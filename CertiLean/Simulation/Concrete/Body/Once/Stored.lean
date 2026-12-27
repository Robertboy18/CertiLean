/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Ground

/-!
# The stored values of the tables of statics and once cells

The source model of a body that reads ground statics and once cells answers the read of a name of
either table with its stored value (`Primitives.withWarmCells`). This module defines those stored
values and proves where they come from:

* `OnceStatics.stored`: the stored values of a table of once cells, with
  `OnceStatics.stored_of_mem` (the name of every entry has its value) and
  `OnceStatics.exists_mem_of_stored` (a name with a stored value is the name of an entry);
* `StaticValues.storedWithCells`: the stored values of a table of statics and of a table of once
  cells, with `StaticValues.storedWithCells_of_static`, `StaticValues.storedWithCells_of_cell` and
  `StaticValues.exists_mem_of_storedWithCells`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318

/-- The stored values of the table of once cells `statics`: the value `statics.value name` for the
name of every entry, and none for the other names. -/
def OnceStatics.stored
    (statics : OnceStatics) (name : Name) : Option CertiLean.Runtime.Value :=
  if statics.cells.any (·.1 == name) then some (statics.value name) else none

/-- The value of every entry of a table of once cells is stored. -/
theorem OnceStatics.stored_of_mem
    {statics : OnceStatics} {name : Name} {slot cell : Clight.Ident}
    (member : (name, slot, cell) ∈ statics.cells) :
    statics.stored name = some (statics.value name) := by
  have any : statics.cells.any (·.1 == name) = true :=
    List.any_eq_true.mpr ⟨_, member, by simp⟩
  simp [OnceStatics.stored, any]

/-- A name with a stored value is the name of an entry of the table. -/
theorem OnceStatics.exists_mem_of_stored
    {statics : OnceStatics} {name : Name} (stored : (statics.stored name).isSome = true) :
    ∃ slot cell, (name, slot, cell) ∈ statics.cells := by
  unfold OnceStatics.stored at stored
  split at stored
  · rename_i any
    obtain ⟨⟨other, slot, cell⟩, member, same⟩ := List.any_eq_true.mp any
    have : other = name := beq_iff_eq.mp same
    subst this
    exact ⟨slot, cell, member⟩
  · cases stored

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime.StaticValues

open Lean
open CertiLean.CompCert.V318

/-- The stored values of the table of statics `statics` and of the table of once cells `cells`,
the argument of `Primitives.withWarmCells` at a body that reads both: the stored value of a name of
`statics` (`StaticValues.stored`), else that of a name of `cells` (`OnceStatics.stored`), and none
for the other names. -/
def storedWithCells (statics : StaticValues) (cells : OnceStatics) (name : Name) :
    Option SourceValue :=
  (statics.stored name).or (cells.stored name)

/-- The name of an entry of the table of statics has its value. -/
theorem storedWithCells_of_static
    {statics : StaticValues} {cells : OnceStatics} {name : Name} {identifier : Clight.Ident}
    (member : (name, identifier) ∈ statics.pointers) :
    statics.storedWithCells cells name = some (statics.value name) := by
  rw [StaticValues.storedWithCells, StaticValues.stored_of_mem member, Option.some_or]

/-- The name of an entry of the table of once cells has its value, when both tables take their
values from the same map. -/
theorem storedWithCells_of_cell
    {pointers : List (Name × Clight.Ident)} {entries : List (Name × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue} {name : Name} {slot cell : Clight.Ident}
    (member : (name, slot, cell) ∈ entries) :
    (StaticValues.mk pointers value).storedWithCells (OnceStatics.mk entries value) name =
      some (value name) := by
  rw [StaticValues.storedWithCells, OnceStatics.stored_of_mem member]
  unfold StaticValues.stored
  split <;> rfl

/-- A name with a stored value is the name of an entry of the table of statics or of the table of
once cells. -/
theorem exists_mem_of_storedWithCells
    {statics : StaticValues} {cells : OnceStatics} {name : Name}
    (found : (statics.storedWithCells cells name).isSome = true) :
    (∃ identifier, (name, identifier) ∈ statics.pointers) ∨
      ∃ slot cell, (name, slot, cell) ∈ cells.cells := by
  unfold StaticValues.storedWithCells at found
  cases staticFound : statics.stored name with
  | some _ => exact .inl (StaticValues.exists_mem_of_stored (by rw [staticFound]; rfl))
  | none =>
    rw [staticFound, Option.none_or] at found
    exact .inr (OnceStatics.exists_mem_of_stored found)

end CertiLean.CompCert.V318.Concrete.Runtime.StaticValues
