/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.FilledCells
public import CertiLean.EndToEnd.Evaluation.Globals

/-! # Checked indices for the cells of a large initializer table -/

public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics

open Lean CertiLean.EmitC CertiLean.EndToEnd

/-- Distinct numbers witness distinct Clight identifiers. The kernel can share the
conversion of a slot or cell identifier across its comparisons. -/
theorem distinctIdentifiers (ids : List Clight.Ident)
    (checked : KeyTrie.nodupCheck (ids.map Clight.Positive.number) = true) :
    ids.Nodup := by
  rw [nodupCheck_eq_natNodupCheck] at checked
  exact nodup_of_natNodupCheck_map _ checked

-- As in `KeyTrie.ofNumbers`, use bits of the whole number to spread
-- identifiers whose first or last few bytes all coincide.
private def indexKey (id : Clight.Ident) := id.number % 65521

/-- Read the slots and once cells in the same program through an index that
preserves the order of the definitions in each bucket. -/
def indexedCells (definitions : List (Clight.Ident × Clight.GlobDef))
    (cells : List (Name × Clight.Ident × Clight.Ident)) (chunk : Name → Clight.MemoryChunk) :
    Bool :=
  let index := KeyTrie.ofList indexKey (KeyTrie.depthFor definitions.length) definitions
  let lookup := fun id => (index.bucket (indexKey id)).lookup id
  cells.all fun entry =>
    match lookup entry.2.1, lookup entry.2.2 with
    | some slot, some cell =>
      cellsDefinedCheck [(entry.2.1, slot), (entry.2.2, cell)] [entry] chunk
    | _, _ => false

/-- An accepted pair of definitions passes the full program's check, even for
a program with repeated identifiers or a collision in the index. -/
theorem of_indexedCells (definitions : List (Clight.Ident × Clight.GlobDef))
    (cells : List (Name × Clight.Ident × Clight.Ident)) (chunk : Name → Clight.MemoryChunk)
    (checked : indexedCells definitions cells chunk = true) :
    cellsDefinedCheck definitions cells chunk = true := by
  simp only [indexedCells, KeyTrie.lookup_bucket_ofList, List.all_eq_true] at checked
  rw [cellsDefinedCheck, List.all_eq_true]
  intro entry mem
  specialize checked entry mem
  split at checked <;> try contradiction
  rename_i slot cell gotSlot gotCell
  by_cases same : entry.2.2 = entry.2.1
  · simp [cellsDefinedCheck, same] at checked
  have diff : (entry.2.2 == entry.2.1) = false := by simp [same]
  simpa [cellsDefinedCheck, List.lookup, diff, gotSlot, gotCell] using checked

end CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics
