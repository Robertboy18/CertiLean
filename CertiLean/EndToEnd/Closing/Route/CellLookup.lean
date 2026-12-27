/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EmitC.NameTable
public import CertiLean.EndToEnd.Closing.Route.Cells

/-! # Name lookups during source replay

Each initializer must see the values read by its own code, and each
referenced value must already have been published. Shared prefixes
make a list scan expensive for large initializer tables.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean CertiLean.EmitC CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit StaticValues OnceStatics)

/-- Share a suffix index across reads of one initializer table. Each
bucket retains the order of the source entries. -/
def lookupName {α : Type} (entries : List (Name × α)) : Name → Option α :=
  (NameTable.ofList (KeyTrie.depthFor entries.length) entries).find

/-- Every query returns the first match in the original table, even when
two names share their final component. -/
theorem lookupName_eq {α : Type} (entries : List (Name × α)) (n : Name) :
    lookupName entries n = entries.lookup n :=
  NameTable.find_ofList _ _ _

attribute [local instance high] Utf8.Name.bytesBEq in
/-- The set of names available for a read. A lookup never supplies a value
for a name that has not been published. -/
def knownName (names : List Name) : Name → Bool :=
  if names.length < 8 then fun n => names.contains n else
    let get := lookupName (names.map (fun n => (n, ())))
    fun n => (get n).isSome

/-- The membership check is exact even for repeated names and collisions. -/
@[simp] theorem knownName_eq (names : List Name) (n : Name) :
    knownName names n = names.contains n := by
  unfold knownName
  rw [Utf8.Name.bytesBEq_eq]
  split
  · rfl
  rename_i many
  clear many
  dsimp only
  rw [lookupName_eq]
  induction names with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, List.lookup, List.contains_cons]
    cases n == x <;> first | exact ih | rfl

/-- Both static objects and once cells map the same name to the same
value. Index their union once per initializer. -/
def readTable (u : CellUnit) (value : Name → Value) : Name → Option Value :=
  let known := knownName (u.pointers.map Prod.fst ++ u.cells.map Prod.fst)
  fun n => if known n then some (value n) else none

/-- Reading the index is exactly a read through the fixed static table
and the cached values, including when the two tables overlap. -/
theorem readTable_eq (u : CellUnit) (value : Name → Value) :
    readTable u value = Closing.tablesStored u.pointers u.cells value := by
  funext n
  have flip (m : Name) : (n == m) = (m == n) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
  simp only [readTable, knownName_eq, List.contains_append, List.contains_map,
    Closing.tablesStored, StaticValues.storedWithCells, StaticValues.stored,
    OnceStatics.stored, List.any_map, Function.comp_def, flip]
  cases u.pointers.any (·.1 == n) <;> cases u.cells.any (·.1 == n) <;> rfl

end CertiLean.EndToEnd.CellReplay
