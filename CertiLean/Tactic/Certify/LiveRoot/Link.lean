/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Frame

/-!
# Storage for a pointer declared by the reader

An external variable has a block number but no allocated bytes. Resolve
that declaration in place with a unit containing only the corresponding
pointer definition. This proves a storage layout, independently of any
effectful action that might later populate it.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory
open CertiLean.CompCert.V318.Concrete.Global

/-- A public, nonvolatile, writable external pointer declaration. -/
def declarationCheck (p : Clight.ProgramInput) (id : Clight.Ident) : Bool :=
  p.publicNames.contains id && p.definitions.any fun entry => entry.1 == id &&
    match entry.2 with
    | .variable ⟨.pointer _ _, [], false, false⟩ => true
    | _ => false

/-- The definition has the declared type and one LP64 word of storage. -/
def supplier (p : Clight.ProgramInput) (id : Clight.Ident) (ty : Clight.CType) :
    Clight.ProgramInput :=
  ⟨[], [(id, .variable ⟨ty, [.space 8], false, false⟩)], [id], p.main⟩

/-- In the allocated link, the original empty block is now a writable
pointer slot. All other initialized blocks retain their concrete contents. -/
structure Backed (p : Clight.ProgramInput) (id : Clight.Ident) (slot : Block)
    (orig linked : State) : Prop where
  symbol : (ofProgram p).findSymbol id = some slot
  valid : orig.validBlock slot
  noWord : orig.load .int64 slot 0 = none
  noCount : orig.load .int32 slot 0 = none
  link : ∃ element attrs merged,
    (id, .variable ⟨.pointer element attrs, [], false, false⟩) ∈ p.definitions ∧
    p.linkInPlace? (supplier p id (.pointer element attrs)) = some merged ∧
    initialMemory merged = some linked
  frontier : orig.nextBlock = linked.nextBlock
  writable : linked.validAccess .int64 slot 0 .writable = true
  agrees : ∀ b, orig.validBlock b → b ≠ slot → orig.AgreesAt linked b

/-- Under unique names every member is found by the definition map. -/
private theorem lookup_member {defs : List (Clight.Ident × Clight.GlobDef)}
    {entry : Clight.Ident × Clight.GlobDef} (unique : (defs.map Prod.fst).Nodup)
    (member : entry ∈ defs) : Clight.definitionMap defs entry.1 = some entry.2 := by
  induction defs with
  | nil => cases member
  | cons head tail ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rw [Clight.definitionMap_cons]
    rcases List.mem_cons.mp member with rfl | after
    · rw [Clight.definitionMap_eq_none_iff.mpr unique.1, ite_eq_left rfl]
      rfl
    · rw [ih unique.2 after]
      rfl

/-- The original external allocation has no readable header or pointer, so
it cannot be an object or a placed pointer global of the static plan. -/
private theorem vacant {p : Clight.ProgramInput} {id : Clight.Ident} {ty : Clight.CType}
    {orig : State} (unique : (p.definitions.map Prod.fst).Nodup)
    (decl : (id, .variable ⟨ty, [], false, false⟩) ∈ p.definitions)
    (init : initialMemory p = some orig) :
    ∃ slot, (ofProgram p).findSymbol id = some slot ∧ orig.validBlock slot ∧
      orig.load .int64 slot 0 = none ∧ orig.load .int32 slot 0 = none := by
  obtain ⟨before, after, allocated, sym, valid, kept⟩ :=
    allocateGlobals_mem_allocateGlobal (ofProgram p) (Global.empty p.publicNames)
      Memory.empty orig _ _ _ rfl unique decl init
  refine ⟨_, sym, kept.validBlock valid, ?_⟩
  rw [← (kept.agrees _ valid).load, ← (kept.agrees _ valid).load]
  simp only [allocateGlobal, initDataListSize, storeZeros, Int.toNat_zero, storeZeroBytes,
    storeInitDataList, State.dropPermission, State.rangePermission, Int.sub_self,
    allOffsets, ↓reduceIte, Option.some.injEq] at allocated
  subst after
  constructor <;> simp [State.load, State.validAccess, State.rangePermission, chunkSize,
    allOffsets, State.hasPermission, State.permissionAt, State.allocate, updateBlock]

/-- The original pointer and the backing slot link at the same type. -/
private theorem resolved (ty : Clight.CType) :
    (Clight.GlobDef.variable ⟨ty, [], false, false⟩).link?
      (.variable ⟨ty, [.space 8], false, false⟩) =
      some (.variable ⟨ty, [.space 8], false, false⟩) := by
  simp [Clight.GlobDef.link?, Clight.GlobVar.link?, Clight.linkInitializers?]

/-- Resolve the one declaration and leave all other entries in place. -/
private theorem linked_entry {p : Clight.ProgramInput} {id : Clight.Ident} {ty : Clight.CType}
    (unique : (p.definitions.map Prod.fst).Nodup)
    (decl : (id, .variable ⟨ty, [], false, false⟩) ∈ p.definitions)
    {entry} (member : entry ∈ p.definitions) :
    Clight.linkEntry (supplier p id ty).definitions entry =
      if entry.1 = id then (id, .variable ⟨ty, [.space 8], false, false⟩) else entry := by
  have found := lookup_member unique decl
  rcases entry with ⟨name, defn⟩
  by_cases eq : name = id
  · subst name
    have same := Option.some.inj ((lookup_member unique member).symm.trans found)
    change defn = _ at same
    subst defn
    simp [Clight.linkEntry, supplier, Clight.definitionMap_cons, resolved]
  · simp [Clight.linkEntry, supplier, Clight.definitionMap_cons, eq]

/-- For the emitted program, verify the link and construct the exact
CompCert initial memory of that link with the pointer slot resolved. -/
theorem back {p : Clight.ProgramInput} {id : Clight.Ident} {orig : State}
    (unique : (p.definitions.map Prod.fst).Nodup) (check : declarationCheck p id = true)
    (init : initialMemory p = some orig) :
    ∃ slot linked, Backed p id slot orig linked := by
  simp only [declarationCheck, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true,
    beq_iff_eq] at check
  obtain ⟨visible, ⟨key, entry⟩, member, eq, shape⟩ := check
  change key = id at eq
  subst key
  dsimp only at shape
  split at shape
  · rename_i element attrs
    let ty := Clight.CType.pointer element attrs
    let unit := supplier p id ty
    let merged := p.merge unit
    have link : p.linkInPlace? unit = some merged := by
      apply Clight.ProgramInput.linkInPlace?_eq_some_iff.mpr
      refine ⟨⟨rfl, ?_, fun _ _ _ => nofun⟩, rfl⟩
      intro k d d' found other
      simp only [unit, supplier, Clight.definitionMap_cons, Clight.definitionMap_nil,
        Option.or] at other
      split at other
      · next h =>
        subst k
        cases other
        cases found.symm.trans (lookup_member unique member)
        exact ⟨visible, List.mem_cons_self, by rw [resolved]; rfl⟩
      · contradiction
    have named : id ∈ p.definitions.map Prod.fst := List.mem_map_of_mem member
    have extra : (unit.definitions.filter fun x => x.1 ∉ p.definitions.map Prod.fst) = [] := by
      simp [unit, supplier, named]
    have entries : merged.definitions = p.definitions.map (Clight.linkEntry unit.definitions) := by
      change _ ++ (unit.definitions.filter fun x => x.1 ∉ p.definitions.map Prod.fst) = _
      rw [extra, List.append_nil]
    have symbols : ∀ k, (ofProgram p).findSymbol k = (ofProgram merged).findSymbol k := by
      intro k
      unfold merged
      rw [ofProgram_merge, extra, List.foldl_nil]
      exact ((resolves_merge p unit).findSymbol_eq k).symm
    obtain ⟨slot, sym, valid, word, header⟩ := vacant unique member init
    obtain ⟨later, alloc, front, kept⟩ := allocate_replacement
      (replace := Clight.linkEntry unit.definitions) (cursor := Global.empty p.publicNames)
      (m := Memory.empty) (n := Memory.empty) symbols sym rfl unique (by
        intro x hx
        rw [linked_entry unique member hx]
        split
        · exact ⟨⟨rfl, trivial⟩, fun _ _ present => by simp at present⟩
        · rfl) rfl (fun _ _ _ => .refl _ _) init
    have actual : initialMemory merged = some later := by
      change allocateGlobals (ofProgram merged) Memory.empty merged.definitions = _
      rw [entries]
      exact alloc
    have provided : (id, .variable ⟨ty, [.space 8], false, false⟩) ∈ merged.definitions := by
      rw [entries]
      exact List.mem_map.mpr ⟨_, member, by rw [linked_entry unique member member]; simp [ty]⟩
    obtain ⟨b, symbol, _, access⟩ := initialMemory_validAccess_writable merged later _ _
      .int64 rfl rfl rfl rfl (Clight.ProgramInput.merge_names_nodup unique (by
        simp [unit, supplier])) provided actual
    rw [← symbols, sym] at symbol
    cases symbol
    exact ⟨_, _, sym, valid, word, header, ⟨_, _, _, member, link, actual⟩, front, access, kept⟩
  · contradiction

end CertiLean.EndToEnd.LiveRoot
