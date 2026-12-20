/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Pack.InitialWorld
import CertiLean.EndToEnd.Closing.Pack.StaticImage

/-! Keep the immutable empty array and the most recent published pointer available to the next call. -/

namespace CertiLean.EndToEnd.Closing.Pack

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall.PersistentPush CertiLean.Source.Ownership.Invariant

/-- The empty array can be shared throughout an initializer chain. Each
push reads this immutable object and allocates its result separately. -/
structure Shared (program : CheckedProgram) (pointers : Pointers) (cells : Cells)
    (address : Name → SourceAddress) (reserved : Block → Prop) (initial : Memory.State)
    (empty : Name) (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop
    extends World program pointers cells address reserved initial w s m where
  image : Image w s m (address empty) 0 []
  fixed : readOnly m (w.embedding (address empty))

variable {program : CheckedProgram} {pointers : Pointers} {cells : Cells}
  {address : Name → SourceAddress} {reserved : Block → Prop} {initial m n : Memory.State}
  {w u : BlockAllocation} {s t : CertiLean.Runtime.State} {input source : Input} {empty : Name}

/-- Construct the shared array and the common world in the program's
initial memory using only checks over emitted declarations. -/
theorem Shared.start (input : Input) (names : List (Name × String)) (cells : Cells)
    (array : Name) (symbol : String) (fuel : Nat)
    (key : (array, symbol) ∈ names)
    (read : input.groundReadCheck names = true)
    (apart : input.cellsApartCheck names cells = true)
    (checked : ∀ e ∈ names, (ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items
      fuel e.2).isSome = true)
    (valid : emptyPointer input.programCertificate.surfaceUnit.items symbol = true)
    (fixed : immutableTarget input.programCertificate.surfaceUnit.items symbol = true) :
    ∃ address reserved initial w s,
      Shared input.program (ids names) cells address reserved initial array w s initial := by
  obtain ⟨address, reserved, initial, w, s, world, image⟩ :=
    boot input names cells array symbol fuel key read apart checked valid
  have found : (array, LP64ClightContext.sourceIdentifier symbol) ∈ ids names :=
    List.mem_map_of_mem (f := fun e : Name × String => (e.1, LP64ClightContext.sourceIdentifier e.2)) key
  obtain ⟨_, sym, _, _, load⟩ := world.placed _ found
  exact ⟨address, reserved, initial, w, s, world, image,
    immutableTarget_readOnly input.programCertificate world.initialized fixed sym load⟩

/-- Reattach the immutable array after the simulated constructor, call
or push. Its payload and the target loads agree across the transition. -/
theorem Shared.advance (world : Shared program pointers cells address reserved initial empty w s m)
    {c : Name × Expr × Clight.Ident × Clight.Ident} (mem : c ∈ cells)
    (change : Transition program reserved c.2.2.1 c.2.2.2 initial m n w u s t)
    (valid : ∀ b, reserved b → n.validBlock b)
    (rel : AllocationStateRelation dispatcherIds reserved u t n)
    (counts : CountsReady 0 u t n)
    (all : ∀ a o, t.heap a = some o → o.header.references = .uncounted) :
    Shared program pointers cells address reserved initial empty u t n := by
  obtain ⟨image, fixed⟩ := change.staticImage world.relation rel counts world.image world.fixed
  exact ⟨world.toWorld.advance mem change valid rel counts all, image, fixed⟩

/-- A prior stage leaves both the persistent object and its actual
pointer in the named cell. -/
structure Published (program : CheckedProgram) (read : source.ObjectColdRead)
    (reserved : Block → Prop) (w : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) (a : SourceAddress) : Prop where
  live : s.Persistent (.heap a)
  hot : (OnceStatics.mk [(read.name, read.slot, read.cell)] fun _ => .heap a).Warm
    program.input reserved w m

/-- Look up the previous result by name and every other pointer in the
common static table. -/
def values (address : Name → SourceAddress) (name : Name) (a : SourceAddress) (n : Name) :
    SourceValue := if n = name then .heap a else .heap (address n)

/-- Build every input obligation from the preceding publication, the
static table and the signature of the consuming initializer. -/
theorem World.consume (world : World input.program pointers cells address reserved initial w s m)
    {members : List Input} {read : input.ObjectColdRead} {ps : Pointers}
    {child : source.ObjectColdRead} {a : SourceAddress}
    (inCells : read.entry ∈ cells) (prior : child.entry ∈ cells)
    (sub : ∀ p ∈ ps, p ∈ pointers) (checked : Input.tableObjectsCheck members ps = true)
    (object : Direct.ofImpureType child.declaration.type = .ok .leanObjectPointer)
    (prev : Published input.program child reserved w s m a) :
    MemberInputs input members read ps [child.entry] (values address child.name a) reserved w s m := by
  have get : values address child.name a child.name = .heap a := by simp [values]
  refine world.inputs inCells sub checked _ ?_ ?_ ?_ ?_
  · intro p mem
    exact ite_eq_right (world.separate child.entry prior p (sub p mem)).1
  · intro e mem
    obtain rfl := List.mem_singleton.mp mem
    change GeneratedValueType (values address child.name a child.name) child.declaration.type
    rw [get]
    exact .heap _ _ object
  · intro e mem
    obtain rfl := List.mem_singleton.mp mem
    simp only [Input.ObjectColdRead.entry, get]
    obtain ⟨o, found, _⟩ := prev.live _ rfl
    exact ⟨prev.live, Option.isSome_iff_exists.mpr ⟨o, found⟩⟩
  · intro e mem
    change e ∈ [(child.name, child.slot, child.cell)] at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨slot, cell, target, hs, rs, hc, rc, one, load, related⟩ :=
      prev.hot _ List.mem_cons_self
    refine ⟨slot, cell, target, hs, rs, hc, rc, one, ?_, ?_⟩
    all_goals simp only [get]; assumption

end CertiLean.EndToEnd.Closing.Pack
