/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Access
public import CertiLean.Tactic.Certify.PersistentRef.Slots
public import CertiLean.Tactic.Certify.Route.Externs

/-!
# Persistent reads and exchanges alongside counted operations

The ordinary route invariant and the representation of all persistent slots are
preserved together. This also gives the numeric tables their usual step laws.
-/

@[expose] public section

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Model.PersistentRef

namespace CertiLean.Tactic.Certify.PersistentRef

open CertiLean.EmitC CertiLean.EmitC.Simulation
open Contract.RefCell

variable {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
  {a : SourceAddress} {old : SourceValue} {action : Action}
  {w : BlockAllocation} {s t : CertiLean.Runtime.State} {m out : Memory.State}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- Marking changes only counts of one-thread objects. It cannot create a new
persistent reference or change the representation of an existing one. -/
theorem Slots.marked {vs : List SourceValue} {words : List Value}
    (slots : Slots w s m) (counts : CountsReady 0 w s m)
    (source : CertiLean.Runtime.ShareRun s vs t) (target : Contract.MarkRun words m out) :
    Slots w t out := by
  intro a o lookup persistent old payload
  have found : s.heap a = some o := by
    rcases source.keeps.2.2 a with same | ⟨x, _, _, single, changed⟩
    · exact same.symm.trans lookup
    · cases Option.some.inj (changed.symm.trans lookup)
      have h := CertiLean.Runtime.RefCount.of_share_uncounted persistent
      exact nomatch h.symm.trans single
  obtain ⟨⟨rc, rcAt, encodes⟩, -, -⟩ := counts _ _ found
  rw [persistent] at encodes
  change rc = 0 at encodes
  have stable := mark_agrees (encodes ▸ rcAt) target
  obtain ⟨container, access⟩ := slots a o found persistent old payload
  exact ⟨ContainerBlock.of_load (.refl _)
      (fun _ header => (SpecialHeader.iff_of_agreesAt stable).mpr header)
      (fun _ => (stable.load _ _).symm) container,
    (stable.validAccess _ _ _).symm.trans access⟩

/-- A sharing pass at the original tie preserves the additional slot representations. -/
theorem Along.shares (shares : SharesObjects (WithCounts 0 good)) :
    SharesObjects (WithCounts 0 (Along good)) := by
  intro _ _ _ _ _ _ _ _ relation tied related run
  obtain ⟨counts, held, slots⟩ := tied
  obtain ⟨out, marked, step⟩ := shares relation ⟨counts, held⟩ related run
  exact ⟨out, marked, step.extension, step.frame, step.relation, step.tied.1,
    step.tied.2, Slots.marked slots counts run marked⟩

/-- Arithmetic on natural and integer helpers preserves all the persistent slots. -/
theorem Along.tableKeeps {base : BlockAllocation} (keeps : TableKeeps ghost base good) :
    TableKeeps ghost base (Along good) :=
  AtBlocks.tableKeeps represented (fun _ _ _ _ rc => nomatch rc) keeps

/-- Run a persistent action at any receiver named by the source execution. Its
slot and every other full persistent slot remain available to later calls. -/
theorem Along.refines (inc : KeepsIncrementZero good) (replace : KeepsReplacement fresh good)
    (write : RefCall.Writable fresh good) (shares : SharesObjects (WithCounts 0 good))
    (step : Step a action s t old) :
    RuleRefines (WithCounts 0 (Along good)) ids ((entry action.op).rule ghost)
      (action.args a) s t old := by
  intro reserved allocation memory words relation tied valid related
  have slot : Slot a allocation s memory := by
    cases step with
    | get cell _ | swap cell _ _ => exact Slots.slot tied.2.2 cell
  obtain ⟨result, later, out, run, steps, value⟩ :=
    PersistentRef.refines (ghost := ghost) (Along.increment inc) (Along.replace replace)
      (Along.writable write) (Along.shares shares) step
      relation ⟨tied.1, tied.2, slot⟩ valid related
  exact ⟨result, later, out, run, ⟨steps.extension, steps.frame, steps.relation,
    steps.tied.1, steps.tied.2.1⟩, value⟩

/-- The actual reference entries with their original result types, for every
counted route that supports releases, sharing and mutable cells. -/
theorem route {need : RouteConfig} {code : Name → Value} {strings : Prop} {base : BlockAllocation}
    (framed : ghost.Framed) (survives : need.survives = true) (step : Step a action s t old) :
    EachRefines (WithCounts 0 (Along (RouteTie need code strings ghost.headed base))) ids
      ((entry action.op).within Contract.Outcomes.all ghost.headed) (action.args a) s t old := by
  obtain ⟨drops, tasks, cells⟩ := RouteNeeds.survives_iff.mp survives
  have := Contract.RefCell.entry_exact (op := action.op)
  exact (Along.refines (RouteTie.tableKeeps framed).increment
    (RouteTie.keepsReplacement framed.headed true) (RefCall.writable drops cells)
    (RouteTie.sharesObjects framed drops tasks) step).each

end CertiLean.Tactic.Certify.PersistentRef
