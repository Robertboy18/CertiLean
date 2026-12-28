/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.CompCert.V318.Concrete.Link
public import CertiLean.Program.InitMem.Preserved

/-!
# Resolving an external global during allocation

When in-place linking replaces one external declaration, the initializers
of all other blocks see the same symbols and keep their original contents.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory
open CertiLean.CompCert.V318.Concrete.Global

variable {m n : State} {b : Block} {e f : Environment}

/-- Agreement of successful initializations at their destination block. -/
private def SameBlock (b : Block) (left right : Option State) : Prop :=
  ∀ ⦃s⦄, left = some s → ∃ t, right = some t ∧ s.AgreesAt t b

/-- A typed store needs only the contents and permissions of its block. -/
private theorem same_store (h : m.AgreesAt n b) (chunk : Clight.MemoryChunk)
    (off : Int) (v : Value) :
    SameBlock b (m.store chunk b off v) (n.store chunk b off v) := by
  unfold State.store
  rw [h.validAccess]
  split
  · intro _ eq
    cases eq
    exact ⟨_, rfl, by simp only [updateBlock, ↓reduceIte, h.contents],
      h.currentPermission, h.maximumPermission⟩
  · exact fun _ => nofun

/-- Restricting the permissions of a block also needs only that block. -/
private theorem same_drop (h : m.AgreesAt n b) (hi : Int) (p : Permission) :
    SameBlock b (m.dropPermission b 0 hi p) (n.dropPermission b 0 hi p) := by
  unfold State.dropPermission
  rw [h.rangePermission]
  split
  · intro _ eq
    cases eq
    refine ⟨_, rfl, h.contents, ?_, ?_⟩
    · simp only [h.currentPermission]
    · simp only [h.maximumPermission]
  · exact fun _ => nofun

/-- Zeroing a range preserves agreement at the new block. -/
private theorem same_zero (h : m.AgreesAt n b) (off : Int) (count : Nat) :
    SameBlock b (storeZeroBytes m b off count) (storeZeroBytes n b off count) := by
  induction count generalizing m n off with
  | zero =>
    intro _ eq
    cases eq
    exact ⟨_, rfl, h⟩
  | succ _ ih =>
    simp only [storeZeroBytes]
    cases eq : m.store .int8Unsigned b off (.int 0) with
    | none => exact fun _ => nofun
    | some _ =>
      obtain ⟨_, stored, agree⟩ := same_store h _ _ _ eq
      rw [stored]
      exact ih agree _

/-- An address initializer observes only the symbol map. -/
private theorem same_data (symbols : ∀ id, e.findSymbol id = f.findSymbol id)
    (h : m.AgreesAt n b) (off : Int) (item : Clight.InitData) :
    SameBlock b (storeInitData e m b off item) (storeInitData f n b off item) := by
  cases item <;> simp only [storeInitData] <;> try exact same_store h _ _ _
  · intro _ eq
    cases eq
    exact ⟨_, rfl, h⟩
  · rw [symbols]
    split
    · exact fun _ => nofun
    · exact same_store h _ _ _

/-- Every initializer successively maintains agreement. -/
private theorem same_dataList (symbols : ∀ id, e.findSymbol id = f.findSymbol id)
    (h : m.AgreesAt n b) (off : Int) (items : List Clight.InitData) :
    SameBlock b (storeInitDataList e b m off items) (storeInitDataList f b n off items) := by
  induction items generalizing m n off with
  | nil =>
    intro _ eq
    cases eq
    exact ⟨_, rfl, h⟩
  | cons item _ ih =>
    simp only [storeInitDataList]
    cases eq : storeInitData e m b off item with
    | none => exact fun _ => nofun
    | some _ =>
      obtain ⟨_, stored, agree⟩ := same_data symbols h _ _ eq
      rw [stored]
      exact ih agree _

/-- The new block is independent of all previously allocated globals. -/
private theorem same_allocate (front : m.nextBlock = n.nextBlock) (hi : Int) :
    (m.allocate 0 hi).1.AgreesAt (n.allocate 0 hi).1 m.nextBlock := by
  constructor <;> simp [State.allocate, updateBlock, front]

/-- Initialization of an unchanged definition depends only on the symbol map
and allocation frontier. Earlier variables may already have been resolved. -/
private theorem same_global (symbols : ∀ id, e.findSymbol id = f.findSymbol id)
    (front : m.nextBlock = n.nextBlock) (entry : Clight.Ident × Clight.GlobDef) :
    SameBlock m.nextBlock (allocateGlobal e m entry) (allocateGlobal f n entry) := by
  rcases entry with ⟨id, fn | v⟩
  · simp only [allocateGlobal, show (n.allocate 0 1).2 = m.nextBlock from front.symm,
      show (m.allocate 0 1).2 = m.nextBlock from rfl]
    exact same_drop (same_allocate front _) _ _
  let size := initDataListSize v.initializers
  simp only [allocateGlobal, show (n.allocate 0 (initDataListSize v.initializers)).2 = m.nextBlock from front.symm,
    show (m.allocate 0 (initDataListSize v.initializers)).2 = m.nextBlock from rfl]
  cases eq : storeZeros (m.allocate 0 size).1 m.nextBlock 0 size with
  | none => exact fun _ => nofun
  | some s =>
    obtain ⟨_, zeroed, h⟩ := same_zero (same_allocate front size) 0 size.toNat eq
    rw [show storeZeros (n.allocate 0 size).1 m.nextBlock 0 size = some _ from zeroed]
    dsimp only
    cases written : storeInitDataList e m.nextBlock s 0 v.initializers with
    | none => exact fun _ => nofun
    | some _ =>
      obtain ⟨_, initialized, agree⟩ := same_dataList symbols h _ _ written
      rw [initialized]
      exact same_drop agree _ _


/-- The link may replace a single definition with one whose initializers are
valid. The original allocation witnesses every other initialization. -/
theorem allocate_replacement
    {id : Clight.Ident} {slot : Block} {cursor : Environment}
    {replace : (Clight.Ident × Clight.GlobDef) → Clight.Ident × Clight.GlobDef}
    {defs : List (Clight.Ident × Clight.GlobDef)} {result : State}
    (symbols : ∀ key, e.findSymbol key = f.findSymbol key)
    (slotOf : (defs.foldl Environment.add cursor).findSymbol id = some slot)
    (index : m.nextBlock = cursor.nextBlock) (nodup : (defs.map Prod.fst).Nodup)
    (rewrite : ∀ entry ∈ defs, if entry.1 = id then
      DefinitionInitializersReady f (replace entry) else replace entry = entry)
    (front : m.nextBlock = n.nextBlock)
    (prior : ∀ b, m.validBlock b → b ≠ slot → m.AgreesAt n b)
    (allocated : allocateGlobals e m defs = some result) :
    ∃ later, allocateGlobals f n (defs.map replace) = some later ∧
      result.nextBlock = later.nextBlock ∧
      ∀ b, result.validBlock b → b ≠ slot → result.AgreesAt later b := by
  induction defs generalizing m n cursor with
  | nil =>
    cases allocated
    exact ⟨_, rfl, front, prior⟩
  | cons entry rest ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rw [List.foldl_cons] at slotOf
    rw [allocateGlobals] at allocated
    cases first : allocateGlobal e m entry with
    | none => rw [first] at allocated; contradiction
    | some s =>
      rw [first] at allocated
      have step : ∃ t, allocateGlobal f n (replace entry) = some t ∧
          (m.nextBlock ≠ slot → s.AgreesAt t m.nextBlock) := by
        have head := rewrite entry List.mem_cons_self
        split at head
        · rename_i named
          have target : m.nextBlock = slot := by
            rw [← named, foldl_findSymbol_of_name_not_mem _ _ _ nodup.1,
              add_findSymbol_self] at slotOf
            exact index.trans (Option.some.inj slotOf)
          obtain ⟨_, done⟩ := allocateGlobal_exists f n _ head
          exact ⟨_, done, fun ne => (ne target).elim⟩
        · obtain ⟨_, done, agree⟩ := same_global symbols front entry first
          exact ⟨_, head.symm ▸ done, fun _ => agree⟩
      obtain ⟨t, placed, fresh⟩ := step
      rw [List.map_cons, allocateGlobals, placed]
      refine ih slotOf ?_ nodup.2 (fun x hx => rewrite x (by exact List.mem_cons_of_mem _ hx))
        ?_ ?_ allocated
      · rw [nextBlock_allocateGlobal first, add_nextBlock, index]
      · rw [nextBlock_allocateGlobal first, nextBlock_allocateGlobal placed, front]
      intro block valid other
      by_cases same : block = m.nextBlock
      · subst block
        exact fresh other
      have earlier : m.validBlock block := by
        unfold State.validBlock at *
        rw [nextBlock_allocateGlobal first, FrontendHelpers.positiveSucc_toNat] at valid
        exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ valid)).resolve_right
          fun eq => same (Clight.Positive.toNat_injective eq)
      have earlier' : n.validBlock block := by
        unfold State.validBlock at *
        rw [← front]
        exact earlier
      exact ((allocateGlobal_preservesExistingBlocks first).agrees _ earlier).symm.trans
        ((prior _ earlier other).trans
          ((allocateGlobal_preservesExistingBlocks placed).agrees _ earlier'))

end CertiLean.EndToEnd.LiveRoot
