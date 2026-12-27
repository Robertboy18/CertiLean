/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Pack.Publication
public import CertiLean.EndToEnd.Closing.Pack.PushReadOnly
public import CertiLean.Tactic.Certify.ArrayPersistent.PushReceipt

/-! # A persistent array push between two publication boundaries -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall
open PersistentPush
open Contract
open CertiLean.Source.Claim

/-- The stage takes arbitrary published roots. It returns the exact source state, the
new array image, the images of the earlier arrays and the memory frame needed to use earlier
cells. A caller can read the new cell directly, feed it or an earlier array to another push, or
use it as a constructor field. -/
def PushStage (input init : Input) (read : input.ObjectColdRead)
    (table : PersistentPush.Table init.program)
    (item array : Name) : Prop :=
  ∀ (value : Name → SourceValue) reserved allocation state initial memory a cap vs,
    Global.initialMemory input.program.input = some initial →
    Access input.program reserved initial memory →
    Inputs input init read table.statics table.cells value reserved allocation state memory →
    value array = .heap a →
    Image allocation state memory a cap vs →
    arrayDataOffset + 8 * pushCapacity vs.length cap < UInt64.size →
    ∀ ghost, Publication.Run input.program (pushRuntime input.program ghost) read memory
      fun released =>
        let final := marked state cap vs (value item)
        ∃ next,
          AllocationStateRelation dispatcherIds reserved next final released ∧
          CountsReady 0 next final released ∧
          (∀ b, reserved b → released.validBlock b) ∧
          (∀ b o, final.heap b = some o → o.header.references = .uncounted) ∧
          Transition input.program reserved read.slot read.cell initial memory released
            allocation next state final ∧
          (OnceStatics.mk [(read.name, read.slot, read.cell)] fun _ => .heap state.next).Warm
            input.program.input reserved next released ∧
          Image next final released state.next (pushCapacity vs.length cap)
            (vs ++ [value item]) ∧
          ∀ b c us, Image allocation state memory b c us → Image next final released b c us

/-- Derive the stage from kernel checks of both table reads, the generated call
and the source builder, at the actual initializer named by the once cell. -/
theorem PushStage.of_checked (input : Input) (read : input.ObjectColdRead) (init : Input)
    (table : PersistentPush.Table init.program) (item array : Name)
    (same : init.program = input.program) (function : init.function = read.initFunction)
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (builder : Builder item array init.code)
    (checked : ∀ runtime, Checked init runtime table)
    (itemIn : item ∈ table.statics.map Prod.fst ++ table.cells.map Prod.fst)
    (arrayIn : array ∈ table.statics.map Prod.fst ++ table.cells.map Prod.fst) :
    PushStage input init read table item array := by
  intro value reserved w s initial m a cap vs initialized kept inputs address image fits ghost
  obtain ⟨rs, rc, valid, relation, counts, all, typed, roots, warm⟩ := inputs
  have ok := checked (pushRuntime init.program ghost)
  have lookup : ∀ name ∈ table.statics.map Prod.fst ++ table.cells.map Prod.fst,
      name ≠ ``Array.push ∧
      tablesStored table.statics table.cells value name = some (value name) := by
    intro name member
    rcases List.mem_append.mp member with static | once
    · obtain ⟨e, h, rfl⟩ := List.mem_map.mp static
      exact ⟨ok.noStatic e h, tablesStored_of_static h⟩
    · obtain ⟨e, h, rfl⟩ := List.mem_map.mp once
      exact ⟨ok.noCell e h, tablesStored_of_cell h⟩
  obtain ⟨other₁, first⟩ := lookup item itemIn
  obtain ⟨other₂, second⟩ := lookup array arrayIn
  rw [address] at second
  obtain ⟨live, present⟩ := roots item itemIn
  have object : CertiLean.Runtime.Value.IsObject (value item) := by
    cases h : value item <;> rw [h] at present <;> first | trivial | contradiction
  obtain ⟨slot, cell, hs, hc, distinct, ws, wc, wl⟩ :=
    TaggedPublication.writable read initialized cells
  have sr := rs slot hs
  have cr := rc cell hc
  have slotPerm := kept.permissions slot sr ⟨_, hs⟩
  have cellPerm := kept.permissions cell cr ⟨_, hc⟩
  rw [← same] at hs hc warm kept ⊢
  intro caller locals temps k dst
  obtain ⟨target, later, next, traces, stored, walked, published, released, steps, ext,
    frame, store, walk, pub, release, loaded, rel, budget, zero, hot, after, earlier⟩ :=
    ok.publish (includesOf_arrayPushCopy (dispatcher init.program) ghost)
      builder other₁ other₂ first second warm typed read.name image relation counts valid
      (fun id b sym => kept.valid b ⟨id, sym⟩) all object live fits sr cr hs hc distinct
      (by rw [slotPerm]; exact ws) (by rw [cellPerm]; exact wc) (by rw [cellPerm]; exact wl)
      caller locals temps k dst
  rw [function] at steps
  have effect := Effect.of_stores store walk pub release
  have saved : ∀ b o, s.heap b = some o → (marked s cap vs (value item)).heap b = some o :=
    fun _ _ found => markedLookup relation.sourceWellFormed.heapBelowNext found
  refine ⟨target, later, traces, released, steps, ⟨slot, cell, stored, walked, published,
    hs, hc, store, walk, pub, release, loaded⟩, next, rel, budget, ?_, zero,
    effect.transition hs hc kept ext frame saved
      (steps.preservesReadOnlyBlocks (pushRuntime_keeps init.program ghost)), hot, after, earlier⟩
  intro b rb
  unfold Memory.State.validBlock
  rw [effect.frontier]
  exact frame.validBlock (valid b rb)

end CertiLean.EndToEnd.Closing.Pack
