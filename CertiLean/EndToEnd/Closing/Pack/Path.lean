/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Pack.Shared
import CertiLean.EndToEnd.Closing.Pack.PushStage

/-! Compose initializer executions through their released Clight memories. -/

namespace CertiLean.EndToEnd.Closing.Pack

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall.PersistentPush
open Contract

/-- A sequence of actual publication runs with a postcondition on its
last memory. Each step still quantifies over every Clight caller frame. -/
structure Path where
  run : Memory.State → (Memory.State → Prop) → Prop
  mono : ∀ {m p q}, run m p → (∀ n, p n → q n) → run m q

variable {input source : Input} {read : input.ObjectColdRead} {child : source.ObjectColdRead}

/-- Lift one checked initializer and its publication trace to a path. -/
def Path.one (read : input.ObjectColdRead) (r : Concrete.Runtime.Interface) : Path where
  run := Publication.Run input.program r read
  mono := by
    intro m p q run next caller locals temps k dst
    obtain ⟨x, later, traces, released, steps, stores, h⟩ := run caller locals temps k dst
    exact ⟨x, later, traces, released, steps, stores, next released h⟩

/-- Append a stage, passing the actual released memory into its call. -/
def Path.thenRun (path : Path) (read : input.ObjectColdRead)
    (r : Concrete.Runtime.Interface) : Path where
  run m q := path.run m fun n => Publication.Run input.program r read n q
  mono := fun run next => path.mono run fun _ h => (Path.one read r).mono h next

/-- An array result carries its precise layout to the immediate consumer.
An opaque pointer needs only persistence and the published slot. -/
def Shape (capacity : Option Nat) (w : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) (a : SourceAddress) : Prop :=
  match capacity with
  | none => True
  | some cap => ∃ vs, Image w s m a cap vs

/-- Execution from a fixed initialized world. At the boundary the static
array and every reserved pointer are still available to the following step. -/
def Prefix (read : input.ObjectColdRead) (ps : Pointers) (cs : Cells) (empty : Name)
    (capacity : Option Nat) (path : Path) : Prop :=
  ∃ address reserved initial, Global.initialMemory input.program.input = some initial ∧
    path.run initial fun m => ∃ w s a,
      Shared input.program ps cs address reserved initial empty w s m ∧
      Published input.program read reserved w s m a ∧ Shape capacity w s m a

variable {ps ptrs : Pointers} {cs : Cells} {empty : Name} {init : Input} {members : List Input}
  {path : Path} {capacity : Option Nat}

/-- Start a chain with a constructor builder over static inputs. Its calls
can be linked helpers in the same emitted module. -/
theorem Fresh.start (stage : Fresh input init read members ptrs [])
    (ready : ∃ address reserved initial w s,
      Shared input.program ps cs address reserved initial empty w s initial)
    (slot : read.entry ∈ cs) (sub : ∀ p ∈ ptrs, p ∈ ps)
    (checked : Input.tableObjectsCheck members ptrs = true) :
    Prefix read ps cs empty none (Path.one read (dispatcher input.program)) := by
  obtain ⟨address, reserved, initial, w, s, world⟩ := ready
  let value := fun name => CertiLean.Runtime.Value.heap (address name)
  have args := world.toWorld.inputs (members := members) (cs := []) (read := read)
    slot sub checked value (fun _ _ => rfl) (by simp) (by simp) (by intro e h; cases h)
  have run := stage.2 value _ _ _ _ _ world.initialized world.access args
  refine ⟨address, reserved, initial, world.initialized,
    (Path.one read (dispatcher input.program)).mono run ?_⟩
  rintro m ⟨u, t, a, rel, counts, live, change, hot, all, valid⟩
  exact ⟨u, t, a, world.advance slot change valid rel counts (all stage.1), ⟨live, hot⟩, trivial⟩

/-- An initializer can consume any previously published pointer, even
an array whose elements alias earlier static objects. -/
theorem Prefix.pack (priorRun : Prefix child ps cs empty capacity path)
    (same : source.program = input.program)
    (stage : Fresh input init read members ptrs [child.entry])
    (slot : read.entry ∈ cs) (prior : child.entry ∈ cs) (sub : ∀ p ∈ ptrs, p ∈ ps)
    (checked : Input.tableObjectsCheck members ptrs = true)
    (object : Direct.ofImpureType child.declaration.type = .ok .leanObjectPointer) :
    Prefix read ps cs empty none (path.thenRun read (dispatcher input.program)) := by
  unfold Prefix at priorRun
  rw [same] at priorRun
  obtain ⟨address, reserved, initial, initialized, run⟩ := priorRun
  refine ⟨address, reserved, initial, initialized, path.mono run ?_⟩
  rintro m ⟨w, s, a, world, prev, _⟩
  have args := world.toWorld.consume (read := read) slot prior sub checked object prev
  have next := stage.2 _ _ _ _ _ _ initialized world.access args
  refine (Path.one read (dispatcher input.program)).mono next ?_
  rintro n ⟨u, t, b, rel, counts, live, change, hot, all, valid⟩
  exact ⟨u, t, b, world.advance slot change valid rel counts (all stage.1), ⟨live, hot⟩, trivial⟩

end CertiLean.EndToEnd.Closing.Pack
