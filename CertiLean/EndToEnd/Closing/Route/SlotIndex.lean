/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellIndex
public import CertiLean.EndToEnd.Closing.Route.CellLookup
public import CertiLean.EndToEnd.Closing.Static.Filled
public import CertiLean.Simulation.Ground.SourceCalls

/-!
# Indexing initializer tables

A large table reads a slot type and checks separation for each cell. The
indices preserve the first occurrence of every Lean name, including when
several names have the same index. Static addresses use the numbers of the
actual Clight identifiers. Every accepted table passes the original checks.
-/

public section

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.ToClight
open CertiLean.EndToEnd.CellReplay (lookupName lookupName_eq)

namespace CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics

/-- Recover the type of the first cell at each name through a shared index. -/
def indexedChunk (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    Name → Clight.MemoryChunk :=
  let get := lookupName cells
  fun name => typeChunk (((get name).map (·.1)).getD (.bvar 0))

/-- A colliding key or a repeated name still selects the first matching type. -/
theorem indexedChunk_eq (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    indexedChunk cells = cellChunk cells := by
  funext name
  simp only [indexedChunk, cellChunk, lookupName_eq]

/-- Slot checks with indexed types imply the same checks with ordinary lookup.
No distinctness or collision assumptions are needed. -/
theorem of_indexedChunk (definitions : List (Clight.Ident × Clight.GlobDef))
    (slots : List (Name × Clight.Ident × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (checked : indexedCells definitions slots (indexedChunk cells) = true) :
    cellsDefinedCheck definitions slots (cellChunk cells) = true := by
  rw [indexedChunk_eq] at checked
  exact of_indexedCells _ _ _ checked

end CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics

namespace CertiLean.EndToEnd.StaticPlan

/-- The C identifiers checked for separation, retaining only positions that
name globals. A missing definition contributes no test to `apartCheck`. -/
private def pointersFor (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) : List Clight.Ident :=
  (names.map fun a => LP64ClightContext.sourceIdentifier a.2) ++
  plan.positions.filterMap fun position =>
    (globalDefinitionAt? items position).map fun row => LP64ClightContext.sourceIdentifier row.name

/-- Check each cell against one name index and one set of static identifiers. -/
def indexedApart (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    Bool :=
  let statics := lookupName names
  let ids := KeyTrie.ofNumbers ((plan.pointersFor items names).map Clight.Positive.number)
  cells.all fun c =>
    (statics c.1).isNone &&
    !ids.hasNumber c.2.2.1.number && !ids.hasNumber c.2.2.2.number

/-- Successful indexed separation proves every comparison against named
statics and every comparison against a position in the plan. -/
private theorem of_indexedApart (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (checked : plan.indexedApart items names cells = true) :
    plan.apartCheck items names cells = true := by
  simp only [indexedApart, List.all_eq_true, Bool.and_eq_true, lookupName_eq,
    Option.isNone_iff_eq_none, KeyTrie.hasNumber_ofNumbers, Bool.not_eq_true',
    Bool.eq_false_iff] at checked
  rw [apartCheck, List.all_eq_true]
  intro cell member
  obtain ⟨⟨absent, slot⟩, guard⟩ := checked cell member
  have apart (id : Clight.Ident) (mem : id ∈ plan.pointersFor items names) :
      id ≠ cell.2.2.1 ∧ id ≠ cell.2.2.2 := by
    have found := List.contains_iff_mem.mpr
      (List.mem_map_of_mem (f := Clight.Positive.number) mem)
    exact ⟨fun eq => slot (eq ▸ found), fun eq => guard (eq ▸ found)⟩
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro static h
    have diff := List.lookup_eq_none_iff.mp absent static h
    exact ⟨fun eq => by simp [eq] at diff, apart _ (List.mem_append_left _ (List.mem_map_of_mem h))⟩
  · intro position h
    cases e : globalDefinitionAt? items position with
    | none => rfl
    | some row =>
      have mem : LP64ClightContext.sourceIdentifier row.name ∈ plan.pointersFor items names := by
        apply List.mem_append_right
        exact List.mem_filterMap.mpr ⟨position, h, by rw [e]; rfl⟩
      simpa using apart _ mem

/-- No successful check is lost by indexing. Equal identifier numbers force
equal identifiers, while two Lean names with one index still compare by name. -/
theorem indexedApart_iff (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    plan.indexedApart items names cells = true ↔ plan.apartCheck items names cells = true := by
  refine ⟨of_indexedApart _ _ _ _, fun checked => ?_⟩
  simp only [indexedApart, List.all_eq_true, Bool.and_eq_true, lookupName_eq,
    Option.isNone_iff_eq_none, KeyTrie.hasNumber_ofNumbers, Bool.not_eq_true', Bool.eq_false_iff]
  intro cell mem
  obtain ⟨free, positions⟩ := of_apartCheck checked mem
  have apart (id) (member : id ∈ plan.pointersFor items names) :
      id ≠ cell.2.2.1 ∧ id ≠ cell.2.2.2 := by
    rcases List.mem_append.mp member with left | right
    · obtain ⟨named, ok, rfl⟩ := List.mem_map.mp left
      exact (free named ok).2
    · obtain ⟨p, ok, hit⟩ := List.mem_filterMap.mp right
      cases found : globalDefinitionAt? items p with
      | none => simp [found] at hit
      | some defn =>
        simp only [found, Option.map_some, Option.some.injEq] at hit
        subst id
        exact positions p ok defn found
  have lift (x : Clight.Ident) (e : ((plan.pointersFor items names).map
      Clight.Positive.number).contains x.number = true) : x ∈ plan.pointersFor items names := by
    obtain ⟨id, h, equal⟩ := List.mem_map.mp (List.contains_iff_mem.mp e)
    rw [Clight.Positive.number_eq_toNat] at equal
    exact Clight.Positive.toNat_injective equal ▸ h
  refine ⟨⟨List.lookup_eq_none_iff.mpr ?_, fun h => (apart _ (lift _ h)).1 rfl⟩,
    fun h => (apart _ (lift _ h)).2 rfl⟩
  intro named h
  simpa using (free named h).1.symm

end CertiLean.EndToEnd.StaticPlan
