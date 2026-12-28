/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Blocks

/-!
# Task.get at selected persistent task blocks

The C rule is exactly `Contract.WaitCall.Get` for both counted tasks
and the persistent task. The scheduler is unchanged and the immutable
word is read from the memory immediately before this call.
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

/-- Each named address lies in the initial allocation. This is all that
is needed in addition to the strengthened tie of the running code. -/
def Registered (slots : Slots) (initial : BlockAllocation) : Prop :=
  ∀ a v, slots a = some v → a < initial.sourceNext

/-- The actual task layout at entry supplies the bound for the selected block. -/
theorem register (rel : AllocationStateRelation ids reserved initial s snapshot)
    (physical : Physical slots initial s snapshot) : Registered slots initial := by
  intro a v chosen
  obtain ⟨_, found, _⟩ := (physical _ _ chosen).1.task
  exact rel.heapAddressBelow found

/-- Both kinds of task use the original C get. Only the relation of
source steps beside which other threads can act includes an extra case. -/
def scheduledEntry (slots : Slots) (gives : ForeignAnswers) : Contract.Entry :=
  (entry .get).beside WaitOp.get.dropped (own slots) (gives.others WaitOp.get.symbol)

/-- A get reads its result from the current memory. Counted tasks use
the usual release, including the last-reference case. Zero-count tasks
use the recorded block fact and the same Get with two no-op count effects. -/
theorem own_refines (framed : ghost.Framed) (on : need.survives = true)
    (registered : Registered slots initial) (run : own slots arguments s t v) :
    RuleRefines (WithCounts 0 (Tie (selected slots initial) need code strings ghost.headed initial))
      ids ((entry .get).rule ghost.headed) (presentBy WaitOp.get.dropped arguments) s t v := by
  intro reserved w m words rel tied live related
  rcases run with ordinary | ⟨ty, a, rfl, chosen, held, rfl⟩
  · obtain ⟨drops, tasks, _⟩ := RouteNeeds.survives_iff.mp on
    exact Tactic.Certify.WaitCall.refinesWith (op := .get) (step (ids := ids) framed.headed)
      (fun h => h.1.tasks tasks) (releases framed drops) ordinary rel tied live related
  · change w.ArgumentsRelation [.heap a] words at related
    rcases related with _ | ⟨pointer, _ | _⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
    have current : selected slots initial (w.embedding a) :=
      ⟨a, v, chosen, (tied.2.1.mpz.1.toBlock_eq (registered _ _ chosen)).symm⟩
    obtain ⟨_, found, fixed, _, payload⟩ := held.task
    have block := tied.2.2 _ _ found fixed current _ payload
    obtain ⟨word, value, get⟩ := read tied.1 held block
    exact ⟨_, _, _, get, .refl rel tied, value⟩

/-- The actual C rule remains valid in the memory reached after arbitrary
allowed preceding changes. Following changes preserve the postcondition. -/
theorem refines (framed : ghost.Framed) [ghost.headed.Route initial]
    (on : need.survives = true) (registered : Registered slots initial)
    {gives : ForeignAnswers} (run : scheduled slots gives arguments s t v) :
    EntryRefines (WithCounts 0 (Tie (selected slots initial) need code strings ghost.headed initial))
      ids (scheduledEntry slots gives) ghost.headed (presentBy WaitOp.get.dropped arguments) s t v :=
  EntryRefines.beside ((holds _).survives framed on).1 ((holds _).survives framed on).2
    (fun run => ⟨.all, rfl, RuleRefines.each (e := entry .get) (own_refines framed on registered run)⟩) run

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask
