/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent.Publication

/-! # Memory effects of a publication

`Effect` states that a publication preserves read-only blocks, the frontier and the write
permissions of globals, and changes no global other than the slot and the cell; `Effect.of_stores`
proves it for the slot store, a mark walk and the two cell stores. `Access` and `Transition`
describe what a later initializer may rely on, and `Effect.transition` composes a call frame with
these stores into a `Transition`. `markKeeps` shows that the source-side mark run
(`CertiLean.Runtime.MarkPersistentRun`) leaves uncounted heap objects unchanged.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack
open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall

/-- Only the two designated globals may change in publication. Permissions
on all globals survive, including on both blocks that received writes. -/
structure Effect (program : Clight.ProgramInput) (slot cell : Block)
    (m n : Memory.State) : Prop where
  readOnly : m.PreservesReadOnlyBlocks n
  frontier : n.nextBlock = m.nextBlock
  permissions : ∀ id b, (Global.ofProgram program).findSymbol id = some b →
    ∀ c i, n.validAccess c b i .writable = m.validAccess c b i .writable
  unchanged : ∀ id b, (Global.ofProgram program).findSymbol id = some b →
    b ≠ slot → b ≠ cell → m.AgreesAt n b

/-- A persistence walk updates count fields without allocating. -/
private theorem frontier_eq {program : Clight.ProgramInput} {m n : Memory.State}
    (h : MarkPersistentMemory program m n) : n.nextBlock = m.nextBlock := by
  induction h with
  | done => rfl
  | mark _ store _ ih => rw [ih, Memory.State.nextBlock_store store]

/-- Each write in the mark walk requires a writable count field. -/
private theorem markReadOnly {program : Clight.ProgramInput} {m n : Memory.State}
    (h : MarkPersistentMemory program m n) : m.PreservesReadOnlyBlocks n := by
  induction h with
  | done => exact .refl _
  | mark _ store _ ih => exact (Memory.State.preservesReadOnlyBlocks_store store).trans ih

/-- Effects on the same two globals compose. -/
theorem Effect.trans {program : Clight.ProgramInput} {slot cell : Block} {m n o : Memory.State}
    (first : Effect program slot cell m n) (second : Effect program slot cell n o) :
    Effect program slot cell m o :=
  ⟨first.readOnly.trans second.readOnly, second.frontier.trans first.frontier,
    fun id b symbol c i => (second.permissions id b symbol c i).trans
      (first.permissions id b symbol c i),
    fun id b symbol bs bc => (first.unchanged id b symbol bs bc).trans
      (second.unchanged id b symbol bs bc)⟩

/-- A store to one of the two globals. -/
theorem Effect.store {program : Clight.ProgramInput} {slot cell b : Block} {m n : Memory.State}
    {chunk : Clight.MemoryChunk} {offset : Int} {target : Value}
    (written : b = slot ∨ b = cell) (store : m.store chunk b offset target = some n) :
    Effect program slot cell m n :=
  ⟨Memory.State.preservesReadOnlyBlocks_store store, Memory.State.nextBlock_store store,
    fun _ _ _ _ _ => Memory.State.validAccess_store store _ _ _ _,
    fun _ _ _ bs bc => Memory.State.store_agreesAt_of_ne
      (fun eq => written.elim (fun h => bs (eq.trans h)) fun h => bc (eq.trans h)) store⟩

/-- A mark walk changes no global. -/
theorem Effect.mark {program : Clight.ProgramInput} {slot cell : Block} {m n : Memory.State}
    {xs ys : List Value} (walk : MarkPersistentMemoryRun program xs m ys n) :
    Effect program slot cell m n :=
  ⟨markReadOnly walk.markPersistentMemory, frontier_eq walk.markPersistentMemory,
    fun _ _ symbol _ _ => ((walk.markPersistentMemory.agreesAt symbol).validAccess ..).symm,
    fun _ _ symbol _ _ => walk.markPersistentMemory.agreesAt symbol⟩

/-- The stores preserve other blocks and the mark walk avoids every
symbol. This works for arrays, constructors and static pointer results. -/
theorem Effect.of_stores {program : Clight.ProgramInput} {slot cell : Block}
    {m stored walked published released : Memory.State} {target : Value}
    (store : m.store .int64 slot 0 target = some stored)
    (walk : MarkPersistentMemoryRun program [target] stored [] walked)
    (publish : walked.store .int32 cell 0 (.int 1) = some published)
    (release : published.store .int32 cell 4 (.int 0) = some released) :
    Effect program slot cell m released :=
  (Effect.store (.inl rfl) store).trans ((Effect.mark walk).trans
    ((Effect.store (.inr rfl) publish).trans (Effect.store (.inr rfl) release)))

open TaggedPublication (globals)

/-- At a publication boundary all symbols remain valid. Future writes use
only reserved globals, allowing ground objects to belong to the source heap. -/
structure Access (program : CheckedProgram) (reserved : Block → Prop)
    (initial m : Memory.State) : Prop where
  valid : ∀ b, globals program b → m.validBlock b
  permissions : ∀ b, reserved b → globals program b →
    ∀ c i, m.validAccess c b i .writable = initial.validAccess c b i .writable

/-- What the next initializer may use of this step. Every block in the
chosen frame outside the two written symbols retains all its contents. -/
structure Transition (program : CheckedProgram) (reserved : Block → Prop)
    (slotId cellId : Clight.Ident) (initial m n : Memory.State)
    (w u : BlockAllocation) (s t : CertiLean.Runtime.State) : Prop where
  readOnly : m.PreservesReadOnlyBlocks n
  access : Access program reserved initial n
  extendsWorld : w.Extends u
  objects : ∀ a o, s.heap a = some o → t.heap a = some o
  frame : ∀ b, reserved b → ∀ id, (Global.ofProgram program.input).findSymbol id = some b →
    (Global.ofProgram program.input).findSymbol slotId ≠ some b →
    (Global.ofProgram program.input).findSymbol cellId ≠ some b → m.AgreesAt n b

/-- Marking never writes a persistent object. In particular, earlier
arrays retain their source payload and capacity. -/
theorem markKeeps {s t : CertiLean.Runtime.State} {xs ys}
    (run : CertiLean.Runtime.MarkPersistentRun xs s ys t)
    {a o} (lookup : s.heap a = some o) (zero : o.header.references = .uncounted) :
    t.heap a = some o := by
  induction run with
  | refl => exact lookup
  | tail step _ ih =>
    apply ih
    cases step with
    | tagged | persistent => exact lookup
    | @mark b _ _ _ _ found counted _ =>
      have ne : a ≠ b := by
        intro h
        subst b
        exact counted (by rw [← Option.some.inj (lookup.symm.trans found)]; exact zero)
      simpa [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, ne] using lookup

/-- Compose the call frame with the mark walk and the stores. -/
theorem Effect.transition {program : CheckedProgram} {reserved : Block → Prop}
    {slotId cellId : Clight.Ident} {initial m later n : Memory.State}
    {w u : BlockAllocation} {s t : CertiLean.Runtime.State} {slot cell : Block}
    (effect : Effect program.input slot cell later n)
    (hs : (Global.ofProgram program.input).findSymbol slotId = some slot)
    (hc : (Global.ofProgram program.input).findSymbol cellId = some cell)
    (access : Access program reserved initial m) (extendsWorld : w.Extends u)
    (frame : m.PreservesReservedBlocks reserved later)
    (objects : ∀ a o, s.heap a = some o → t.heap a = some o)
    (readOnly : m.PreservesReadOnlyBlocks later) :
    Transition program reserved slotId cellId initial m n w u s t := by
  refine ⟨readOnly.trans effect.readOnly, ⟨?_, ?_⟩, extendsWorld, objects, ?_⟩
  · intro b hb
    unfold Memory.State.validBlock
    rw [effect.frontier]
    exact frame.validBlock (access.valid b hb)
  · intro b rb gb c i
    obtain ⟨id, symbol⟩ := gb
    rw [effect.permissions id b symbol, ← (frame.agrees b rb).validAccess]
    exact access.permissions b rb ⟨id, symbol⟩ c i
  · intro b rb id symbol bs bc
    exact (frame.agrees b rb).trans (effect.unchanged id b symbol
      (fun eq => bs (eq.symm ▸ hs)) (fun eq => bc (eq.symm ▸ hc)))
end CertiLean.EndToEnd.Closing.Pack
