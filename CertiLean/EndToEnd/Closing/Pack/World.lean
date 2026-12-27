/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Pack.Publication
public import CertiLean.EndToEnd.Closing.Static.Publication

/-! Preserve static pointers and reserved blocks across initializer calls. -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Ownership.Invariant

/-- The relation retained between calls, including every static pointer
needed later and the locations of all slots in the chain. -/
structure World (program : CheckedProgram) (pointers : Pointers) (cells : Cells)
    (address : Name → SourceAddress) (reserved : Block → Prop) (initial : Memory.State)
    (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop where
  initialized : Global.initialMemory program.input = some initial
  placed : (GroundStatics.mk pointers address).Placed program.input reserved w m
  reserve : ∀ b, OnceStatics.CellBlock program.input (cells.map fun e => (e.1, e.2.2)) b → reserved b
  separate : ∀ c ∈ cells, ∀ p ∈ pointers, p.1 ≠ c.1 ∧ c.2.2.1 ≠ p.2 ∧ c.2.2.2 ≠ p.2
  valid : ∀ b, reserved b → m.validBlock b
  access : Access program reserved initial m
  relation : AllocationStateRelation dispatcherIds reserved w s m
  counts : CountsReady 0 w s m
  persistent : ∀ a o, s.heap a = some o → o.header.references = .uncounted
  roots : ∀ e ∈ pointers, ∃ o, s.heap (address e.1) = some o

variable {program : CheckedProgram} {pointers : Pointers} {cells : Cells}
  {address : Name → SourceAddress} {reserved : Block → Prop} {initial m n : Memory.State}
  {w u : BlockAllocation} {s t : CertiLean.Runtime.State} {input : Input}

/-- Extend the common world over one publication. The same source
addresses still identify the registered ground pointers. -/
theorem World.advance (world : World program pointers cells address reserved initial w s m)
    {c : Name × Expr × Clight.Ident × Clight.Ident} (mem : c ∈ cells)
    (change : Transition program reserved c.2.2.1 c.2.2.2 initial m n w u s t)
    (valid : ∀ b, reserved b → n.validBlock b)
    (rel : AllocationStateRelation dispatcherIds reserved u t n)
    (counts : CountsReady 0 u t n)
    (all : ∀ a o, t.heap a = some o → o.header.references = .uncounted) :
    World program pointers cells address reserved initial u t n := by
  refine ⟨world.initialized, ?_, world.reserve, world.separate, valid, change.access, rel, counts, all, ?_⟩
  · intro p member
    obtain ⟨b, sym, rb, below, load⟩ := world.placed p member
    obtain ⟨-, slot, cell⟩ := world.separate c mem p member
    have inject := (Global.ofProgram_symbolsDistinct program.input).injective
    have frame := change.frame b rb p.2 sym
      (fun eq => slot (inject _ _ _ eq sym)) (fun eq => cell (inject _ _ _ eq sym))
    refine ⟨b, sym, rb, Nat.lt_of_lt_of_le below change.extendsWorld.sourceBound, ?_⟩
    rw [← frame.load, change.extendsWorld.toBlock_eq below]
    exact load
  · intro p h
    obtain ⟨o, lookup⟩ := world.roots p h
    exact ⟨o, change.objects _ _ lookup⟩

/-- The caller world of an initializer whose statics are placed and whose cells are warm with
persistent objects. They can be static objects or the results of earlier stages. -/
theorem World.tables (world : World program pointers cells address reserved initial w s m)
    {members : List Input} {ps : Pointers} {cs : Cells} {v : Name → SourceValue}
    (checked : Input.tableObjectsCheck members ps = true)
    (placed : (StaticValues.mk ps v).Placed program.input reserved w m)
    (typed : ∀ e ∈ cs, GeneratedValueType (v e.1) e.2.1)
    (present : ∀ n ∈ ps.map Prod.fst ++ cs.map Prod.fst, s.Persistent (v n) ∧ PresentValue s (v n))
    (warm : (OnceStatics.mk (cs.map fun e => (e.1, e.2.2)) v).Warm program.input reserved w m) :
    TableInputs program members ps cs v reserved w s m :=
  ⟨world.valid, world.relation, world.counts, world.persistent, typed, present,
    fun member h => placed.placedAt (Input.of_tableObjectsCheck checked member h), warm⟩

/-- The two globals that a stage of the entry `c` writes are reserved. -/
theorem World.slots (world : World program pointers cells address reserved initial w s m)
    {c : Name × Expr × Clight.Ident × Clight.Ident} (mem : c ∈ cells) :
    (∀ b, (Global.ofProgram program.input).findSymbol c.2.2.1 = some b → reserved b) ∧
      ∀ b, (Global.ofProgram program.input).findSymbol c.2.2.2 = some b → reserved b :=
  have entry := List.mem_map_of_mem (f := fun e : Name × Expr × Clight.Ident × Clight.Ident =>
    (e.1, e.2.2)) mem
  ⟨fun b h => world.reserve b ⟨_, entry, .inl h⟩, fun b h => world.reserve b ⟨_, entry, .inr h⟩⟩

/-- Pull the local tables of an initializer out of a larger world.
Its cell values can be the results of earlier stages. -/
theorem World.inputs {input : Input}
    (world : World input.program pointers cells address reserved initial w s m)
    {members : List Input} {read : input.ObjectColdRead} {ps : Pointers} {cs : Cells}
    (inCells : read.entry ∈ cells) (sub : ∀ p ∈ ps, p ∈ pointers)
    (checked : Input.tableObjectsCheck members ps = true)
    (v : Name → SourceValue) (static : ∀ p ∈ ps, v p.1 = .heap (address p.1))
    (typed : ∀ e ∈ cs, GeneratedValueType (v e.1) e.2.1)
    (present : ∀ e ∈ cs, s.Persistent (v e.1) ∧ PresentValue s (v e.1))
    (warm : (OnceStatics.mk (cs.map fun e => (e.1, e.2.2)) v).Warm input.program.input reserved w m) :
    MemberInputs input members read ps cs v reserved w s m := by
  refine ⟨(world.slots inCells).1, (world.slots inCells).2, world.tables checked ?_ typed ?_ warm⟩
  · intro p h
    have held := GroundStatics.placed_iff.mp world.placed p (sub p h)
    dsimp only
    rw [static p h]
    exact held
  · intro name found
    rcases List.mem_append.mp found with left | right
    · obtain ⟨p, h, rfl⟩ := List.mem_map.mp left
      obtain ⟨o, eq⟩ := world.roots p (sub p h)
      rw [static p h]
      refine ⟨fun a e => ?_, Option.isSome_iff_exists.mpr ⟨o, eq⟩⟩
      cases e
      exact ⟨o, eq, world.persistent _ _ eq⟩
    · obtain ⟨e, h, rfl⟩ := List.mem_map.mp right
      exact present e h

end CertiLean.EndToEnd.Closing.Pack
