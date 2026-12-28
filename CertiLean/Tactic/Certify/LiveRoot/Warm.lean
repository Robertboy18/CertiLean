/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Runs

/-!
# Adding an imported pointer to a warm table

The single store to the supplied slot preserves the values returned by
all of the reader's direct and once initializers. Its ordinary statics
may have scalar signatures.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- Keep all startup results except the name supplied by the caller. -/
def imported (value : Name → SourceValue) (key : Name × String) (root : SourceAddress) :
    Name → SourceValue :=
  fun name => if name = key.1 then .heap root else value name

/-- Every other pointer is placed before the store. The reader's named
cells must be distinct from the imported name and its pointer slot. -/
def coversWarm (key : Name × String) (pointers available : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Bool :=
  pointers.contains (entry key) &&
    (pointers.all fun x => if x.1 = key.1 then x.2 == (entry key).2
      else x.2 != (entry key).2 && available.contains x) &&
    cells.all fun c =>
      c.1 != key.1 && c.2.2.1 != (entry key).2 && c.2.2.2 != (entry key).2

variable {key : Name × String} {p : Clight.ProgramInput} {slot : Block}
  {members own : List Closing.Input}
  {pointers available : List (Name × Clight.Ident)}
  {cells filled : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {value : Name → SourceValue} {keep : Block → Prop}
  {w : BlockAllocation} {s : CertiLean.Runtime.State} {before after : Memory.State}
  {root : SourceAddress} {layout : RouteNeeds} {codes : Name → Value} {strings : Prop}

/-- The root changes no type assertion about a filled cell. -/
theorem importedTyped
    (table : coversWarm key pointers available cells = true)
    (typed : ∀ c ∈ cells, GeneratedValueType (value c.1) c.2.1) :
    ∀ c ∈ cells, GeneratedValueType (imported value key root c.1) c.2.1 := by
  intro c h
  simp only [coversWarm, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at table
  simpa only [imported, (table.2 c h).1.1, ↓reduceIte] using typed c h

/-- All earlier stores and the supplied pointer are simultaneously ready
at every member of the reader. -/
theorem warm {earlierWorld : BlockAllocation} {prior : Memory.State}
    (symbol : (Global.ofProgram p).findSymbol (entry key).2 = some slot)
    (inside : keep slot)
    (table : coversWarm key pointers available cells = true)
    (objects : Closing.Input.tableObjectsCheck own [entry key] = true)
    (included : own ⊆ members) (seen : cells ⊆ filled)
    (earlier : Closing.TablesWarm members p available filled value keep earlierWorld prior)
    (extension : earlierWorld.Extends w)
    (unchanged : ∀ b, keep b → b ≠ slot → prior.AgreesAt before b)
    (held : HeapHeld layout codes strings keep w s after)
    (found : s.Persistent (.heap root))
    (store : before.store .int64 slot 0 (.pointer (w.embedding root) Offset.zero) = some after)
    (load : after.load .int64 slot 0 = some (.pointer (w.embedding root) Offset.zero)) :
    Closing.TablesWarm own p pointers cells (imported value key root) keep w after := by
  have other {id b} (sym : (Global.ofProgram p).findSymbol id = some b)
      (different : id ≠ (entry key).2) (res : keep b) : prior.AgreesAt after b := by
    suffices ne : b ≠ slot from
      (unchanged b res ne).trans (Memory.State.store_agreesAt_of_ne ne store)
    intro same
    subst b
    exact different ((Global.ofProgram_symbolsDistinct p).injective _ _ _ sym symbol)
  simp only [coversWarm, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at table
  have one : (StaticValues.mk [entry key] (imported value key root)).Placed p keep w after := by
    intro x member
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨_, address, _⟩ := found _ rfl
    simp only [entry, imported, ↓reduceIte]
    exact ⟨slot, _, symbol, inside, trivial, load, held.pointer address⟩
  constructor
  · intro member h x listed
    have here := table.1.2 x listed
    split at here
    · rename_i same
      have eq : x = entry key := Prod.ext same (beq_iff_eq.mp here)
      subst x
      exact one.placedAt (Closing.Input.of_tableObjectsCheck objects member h) _ List.mem_cons_self
    · rename_i different
      simp only [Bool.and_eq_true, bne_iff_ne] at here
      obtain ⟨b, word, sym, res, typed, read, rel⟩ :=
        earlier.1 member (included h) x (List.contains_iff_mem.mp here.2)
      simp only [imported, different, ↓reduceIte]
      exact ⟨b, word, sym, res, typed, ((other sym here.1 res).load _ _).symm.trans read, rel.transport extension⟩
  · intro x h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    obtain ⟨a, b, target, sym, res, flag, valid, on, read, rel⟩ :=
      earlier.2 _ (List.mem_map_of_mem (seen hc))
    obtain ⟨⟨different, ne⟩, ne'⟩ := table.2 c hc
    simp only [imported, different, ↓reduceIte]
    exact ⟨a, b, target, sym, res, flag, valid, ((other flag ne' valid).load _ _).symm.trans on,
      ((other sym ne res).load _ _).symm.trans read, rel.transport extension⟩

end CertiLean.EndToEnd.LiveRoot
