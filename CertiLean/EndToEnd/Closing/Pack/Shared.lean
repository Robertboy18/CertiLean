/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Pack.InitialWorld
public import CertiLean.EndToEnd.Closing.Pack.StaticImage

/-! Keep the immutable empty array available to every call and state what a published cell leaves. -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall.PersistentPush CertiLean.Source.Ownership.Invariant

/-- The empty array, when the chain reads one, can be shared throughout an initializer chain.
Each push reads this immutable object and allocates its result separately. -/
structure Shared (program : CheckedProgram) (pointers : Pointers) (cells : Cells)
    (address : Name → SourceAddress) (reserved : Block → Prop) (initial : Memory.State)
    (empty : Option Name) (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) :
    Prop extends World program pointers cells address reserved initial w s m where
  image : ∀ e ∈ empty, Image w s m (address e) 0 []
  fixed : ∀ e ∈ empty, readOnly m (w.embedding (address e))
  pointer : ∀ e ∈ empty, ∃ id, (e, id) ∈ pointers

variable {program : CheckedProgram} {pointers : Pointers} {cells : Cells}
  {address : Name → SourceAddress} {reserved : Block → Prop} {initial m n : Memory.State}
  {w u : BlockAllocation} {s t : CertiLean.Runtime.State} {input source : Input}
  {empty : Option Name}

/-- Construct the shared array, if any, and the common world in the program's
initial memory using only checks over emitted declarations. -/
theorem Shared.start (input : Input) (names : List (Name × String)) (cells : Cells)
    (empty : Option (Name × String)) (fuel : Nat)
    (key : (empty.all fun e => names.contains e) = true)
    (read : input.groundReadCheck names = true)
    (apart : input.cellsApartCheck names cells = true)
    (checked : ∀ e ∈ names, (ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items
      fuel e.2).isSome = true)
    (valid : (empty.all fun e =>
      emptyPointer input.programCertificate.surfaceUnit.items e.2) = true)
    (fixed : (empty.all fun e =>
      immutableTarget input.programCertificate.surfaceUnit.items e.2) = true) :
    ∃ address reserved initial w s,
      Shared input.program (ids names) cells address reserved initial (empty.map (·.1)) w s
        initial := by
  obtain ⟨address, reserved, initial, w, s, world, image⟩ :=
    boot input names cells empty fuel key read apart checked valid
  have found : ∀ e ∈ empty, (e.1, LP64ClightContext.sourceIdentifier e.2) ∈ ids names :=
    fun e mem => List.mem_map_of_mem
      (f := fun e : Name × String => (e.1, LP64ClightContext.sourceIdentifier e.2))
      (List.contains_iff_mem.mp ((Option.all_eq_true _ _).mp key e mem))
  refine ⟨address, reserved, initial, w, s, world, ?_, ?_, ?_⟩ <;> intro a named <;>
    obtain ⟨e, mem, rfl⟩ := Option.map_eq_some_iff.mp named
  · exact image e mem
  · obtain ⟨_, sym, _, _, load⟩ := world.placed _ (found e mem)
    exact immutableTarget_readOnly input.programCertificate world.initialized
      ((Option.all_eq_true _ _).mp fixed e mem) sym load
  · exact ⟨_, found e mem⟩

/-- Reattach the immutable array after the simulated constructor, call
or push. Its payload and the target loads agree across the transition. -/
theorem Shared.advance (world : Shared program pointers cells address reserved initial empty w s m)
    {c : Name × Expr × Clight.Ident × Clight.Ident} (mem : c ∈ cells)
    (change : Transition program reserved c.2.2.1 c.2.2.2 initial m n w u s t)
    (valid : ∀ b, reserved b → n.validBlock b)
    (rel : AllocationStateRelation dispatcherIds reserved u t n)
    (counts : CountsReady 0 u t n)
    (all : ∀ a o, t.heap a = some o → o.header.references = .uncounted) :
    Shared program pointers cells address reserved initial empty u t n :=
  ⟨world.toWorld.advance mem change valid rel counts all,
    fun e h => (change.staticImage world.relation rel counts (world.image e h) (world.fixed e h)).1,
    fun e h => (change.staticImage world.relation rel counts (world.image e h) (world.fixed e h)).2,
    world.pointer⟩

/-- A prior stage leaves both the persistent object and its actual
pointer in the named cell. -/
structure Published (program : CheckedProgram) (read : source.ObjectColdRead)
    (reserved : Block → Prop) (w : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) (a : SourceAddress) : Prop where
  live : s.Persistent (.heap a)
  hot : (OnceStatics.mk [(read.name, read.slot, read.cell)] fun _ => .heap a).Warm
    program.input reserved w m

end CertiLean.EndToEnd.Closing.Pack
