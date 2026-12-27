/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Ground
public import CertiLean.EndToEnd.Closing.Once.Cold
public import CertiLean.EndToEnd.Closing.Route.Shared
public import CertiLean.EndToEnd.Evaluation.Globals

/-!
# Name checks shared across a module

Each declaration must be distinct from the other declarations, the ground
statics and the once cells. The table checks share the resolver and use an
index of each table. A collision still checks the complete names.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input

open Lean CertiLean.EmitC CertiLean.CompCert.V318

/-- A different current declaration does not change the functions found
in a recording. The checked resolution is unique. -/
private theorem requireAt_eq (input reference : Input)
    (same : input.recording = reference.recording) (name : Name) :
    Direct.requireFunction input.directContext name =
      Direct.requireFunction reference.directContext name := by
  rw [contextAt input reference same]
  rfl

/-- A member needs its own freshness test, even for tables checked by another
member. A shared name index selects the bucket for the member. -/
def freshNames {α : Type} (input : Input) (table : List (Name × α)) : Bool :=
  let names := KeyTrie.ofList EmitC.Name.index (KeyTrie.depthFor table.length) table
  let name := input.declaration.name
  ((names.bucket (EmitC.Name.index name)).lookup name).isNone

/-- Lookup in the bucket has exactly the same result as a search of the
whole table, including when different names have the same index. -/
private theorem of_freshNames {α : Type} {input : Input} {table : List (Name × α)}
    (fresh : input.freshNames table = true) :
    ∀ entry ∈ table, entry.1 ≠ input.declaration.name := by
  simp only [freshNames, KeyTrie.lookup_bucket_ofList, Option.isNone_iff_eq_none,
    List.lookup_eq_none_iff] at fresh
  exact fun entry mem => (bne_iff_ne.mp (fresh entry mem)).symm

/-- Every lookup made for a ground static has the same external-call mode
throughout the file. Check only the name of the current member afresh. -/
theorem staticTableAt (input reference : Input) (same : input.recording = reference.recording)
    (pointers : List (Name × Clight.Ident))
    (checked : reference.staticTableCheck pointers = true)
    (fresh : input.freshNames pointers = true) : input.staticTableCheck pointers = true := by
  rw [staticTableCheck, List.all_eq_true] at checked ⊢
  intro entry mem
  refine Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (of_freshNames fresh entry mem), ?_⟩
  rw [requireAt_eq input reference same]
  exact (Bool.and_eq_true_iff.mp (checked entry mem)).2

/-- The same lookup proof applies to the table of once cells. -/
theorem onceCellsAt (input reference : Input) (same : input.recording = reference.recording)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (checked : reference.onceCellsCheck cells = true)
    (fresh : input.freshNames cells = true) : input.onceCellsCheck cells = true := by
  rw [onceCellsCheck, List.all_eq_true] at checked ⊢
  intro entry mem
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (of_freshNames fresh entry mem), ?_⟩
  rw [requireAt_eq input reference same]
  exact (Bool.and_eq_true_iff.mp (checked entry mem)).2

/-- Distinct indices suffice for distinct declarations. If two indices
coincide, the ordinary test on names decides the same obligation. -/
theorem distinctMembers (members : List Input)
    (ok : let names := members.map fun m => m.declaration.name
          (KeyTrie.nodupCheck (names.map EmitC.Name.index) || decide names.Nodup) = true) :
    (members.map fun m => m.declaration.name).Nodup := by
  dsimp only at ok
  rw [Bool.or_eq_true, nodupCheck_eq_natNodupCheck] at ok
  exact ok.elim (nodup_of_natNodupCheck_map _) of_decide_eq_true

/-- The module and the individual body checks require the same separation of
declarations from both tables. Lookup in the two indices proves it for all members. -/
theorem separateTables (members : List Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (fresh : members.all (fun m => m.freshNames pointers && m.freshNames cells) = true) :
    ∀ d ∈ members.map Input.declaration,
      (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1 := by
  rintro d hd
  obtain ⟨m, mem, rfl⟩ := List.mem_map.mp hd
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fresh m mem)
  exact ⟨fun entry h => (of_freshNames both.1 entry h).symm,
    fun entry h => (of_freshNames both.2 entry h).symm⟩

end CertiLean.EndToEnd.Closing.Input
