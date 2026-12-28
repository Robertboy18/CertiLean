/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Persistent
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Support

/-!
# The actual C task blocks throughout execution

The ordinary tie carries pending or finished counted tasks. This extra
predicate covers selected persistent finished tasks without any new
hypothesis about what happens during the call.
-/
@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FixedTask

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (WaitOp ForeignAnswers)
open CertiLean.Source.Model.FixedTask
open Contract.WaitCall

variable {slots : Slots} {initial w : BlockAllocation} {s t : CertiLean.Runtime.State}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {snapshot m : Memory.State} {v : SourceValue} {word : Value} {a : SourceAddress}
  {ghost : MpzGhost} {code : Name → Value} {strings : Prop}
  {need : RouteConfig} {arguments : List SourceValue} {focus : Block → Prop}

/-- The blocks selected at entry. The predicate travels through all
extensions of the allocation and never identifies a new task with an old one. -/
def selected (slots : Slots) (initial : BlockAllocation) (b : Block) : Prop :=
  ∃ a v, slots a = some v ∧ initial.embedding a = b

/-- Read the stored word of every selected persistent finished task. -/
def Holds (focus : Block → Prop) (w : BlockAllocation) (o : CertiLean.Runtime.HeapObject)
    (m : Memory.State) (b : Block) : Prop :=
  o.header.references = .uncounted → focus b →
    ∀ v, o.payload = .task (.finished v) → TaskBlock w (.task (.finished v)) m b

/-- Count transitions, allocation extensions and writes at other blocks
preserve the layout and value of a selected persistent task. -/
theorem holds (focus : Block → Prop) : AtBlocks.OnPersistent (Holds focus) := by
  refine ⟨?_, fun _ _ _ _ counted fixed => absurd fixed counted⟩
  refine BlockFact.of_asked (asked := fun rc => rc = .uncounted)
    (kept := fun w payload m b => focus b → ∀ v, payload = .task (.finished v) →
      TaskBlock w (.task (.finished v)) m b) ?_ ?_
  · rintro refs _ (change | ⟨_, change⟩) rfl
    · cases refs with
      | uncounted => rfl
      | stuck => cases change
      | singleThreaded n | multiThreaded n =>
        match n with
        | 0 | 1 | _ + 2 => cases change
    · cases refs with
      | uncounted => rfl
      | stuck => cases change
      | singleThreaded | multiThreaded =>
        rw [CertiLean.Runtime.RefCount.increment] at change
        split at change <;> cases change
  · intro _ _ _ _ _ _ ext headers loads stores frees old selected v payload
    exact TaskBlock.of_load ext headers loads stores frees (old selected v payload)

/-- Actual physical slots imply the block invariant. The initial
embedding distinguishes them from every other live object. -/
theorem Physical.holds (physical : Physical slots initial s snapshot)
    (rel : AllocationStateRelation ids reserved initial s snapshot) :
    AtBlocks (Holds (selected slots initial)) initial s snapshot := by
  rintro a o found _ ⟨other, v, chosen, same⟩ r payload
  obtain ⟨held, block⟩ := physical _ _ chosen
  obtain ⟨_, lookup, _, _, saved⟩ := held.task
  cases initial.embedding.injective_below (rel.heapAddressBelow lookup) (rel.heapAddressBelow found) same
  cases Option.some.inj (lookup.symm.trans found)
  cases saved.symm.trans payload
  exact block

/-- The strengthened tie over the regular effects of the counted route. -/
def Tie (focus : Block → Prop) (need : RouteConfig) (code : Name → Value) (strings : Prop)
    (ghost : MpzGhost) (initial : BlockAllocation) :=
  AtBlocks.Along (Holds focus) (RouteTie need code strings ghost initial)

/-- Constructors and closures cannot create task blocks. -/
theorem keeps (focus : Block → Prop) (ids : ProjectionHeaderClight.Identifiers)
    (code : Name → Value) : RouteKeeps ids code (AtBlocks (Holds focus)) :=
  AtBlocks.routeKeeps ids code (holds focus).fact
    (fun ctor _ _ _ payload => nomatch ctor.symm.trans payload)
    (fun closure _ _ _ payload => nomatch closure.symm.trans payload)

/-- The ordinary reference, byte-array and body checks leave selected task blocks intact. -/
theorem preserved (focus : Block → Prop) : AtBlocks.Preserved (Holds focus) where
  toOnPersistent := holds focus
  keeps := keeps focus
  byteArray := fun _ _ _ _ _ _ _ payload _ _ _ task => nomatch payload.symm.trans task
  reference := fun _ _ _ _ _ payload _ _ _ _ _ task => nomatch payload.symm.trans task

/-- Every ordinary body step carries the block facts. -/
theorem step (framed : ghost.Framed) :
    KeepsRouteStep need.scalars ids code (Tie focus need code strings ghost initial) :=
  (preserved focus).step framed

/-- Arithmetic headers allocate big integers with counted ownership. -/
theorem tableKeeps (framed : ghost.Framed) [ghost.headed.Route initial] :
    TableKeeps ghost.headed initial (Tie focus need code strings ghost.headed initial) :=
  (preserved focus).tableKeeps framed

/-- The strengthened tie supports release of arbitrary owned trees. -/
theorem releases (framed : ghost.Framed) (drops : need.drops = true) :
    ReleasesObjects (WithCounts 0 (Tie focus need code strings ghost.headed initial)) :=
  (preserved focus).releases framed drops

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
