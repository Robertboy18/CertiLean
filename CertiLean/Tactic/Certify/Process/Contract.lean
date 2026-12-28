/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Observe
public import CertiLean.Tactic.Certify.Process.Foreign
public import CertiLean.Simulation.Concrete.Call.TableCalls
public import CertiLean.Simulation.Concrete.Body.ArrayCheck

/-!
# Process contracts on LP64

Each externally supplied response keeps its full set of possible allocations.
The C inputs are read from the actual emitted parameter list, and each C
effect on a returned argument uses the block of that argument.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall Shape)
open CertiLean.Source.Model.Process

/-- Select the SpawnArgs or Child word after dropping the world token. -/
def root? : Op → List Value → Option Value
  | .spawn, [root] => some root
  | .takeStdin, [_, root] | .wait, [_, root] => some root
  | _, _ => none

/-- Reads before allocation. On a wait the handle comes from field three
of the child, not from the unused configuration parameter. -/
def observes (ghost : MpzGhost) (m : Memory.State) (root : Value) (input : Answer) : Op → Prop
  | .spawn => spawnShape.Has [] input ∧ Contract.Spells ghost m input root
  | .wait => ∃ handle, Nested.project m root [.ctor 3] = some handle ∧
      Contract.ReadsParam ghost m (.handle false) handle input
  | .takeStdin => True

/-- One part consists of all possible block placements for this reply. -/
def part (op : Op) (input : Answer) (x : Source.Model.Nested.Result) : Contract.Outcomes :=
  fun ghost words m r out => ∃ root, root? op words = some root ∧
    observes ghost m root input op ∧ Nested.Output x (op != .wait) ghost root m r out

/-- The two calls into the host use the caller's answer relation. An entry
offers one part for every permitted result on every observed input. -/
def entry (cls : Classes) (gives : ForeignAnswers) (op : Op) : Contract.Entry where
  spec := Contract.foreignSpec (row op)
  rule ghost words m v out :=
    ∃ input x, Allows cls gives op input x ∧ part op input x ghost words m v out
  parts outcome := ∃ input x, Allows cls gives op input x ∧ outcome = part op input x

variable {need : RouteConfig} {code : Name → Value} {strings : Prop}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {w initial : BlockAllocation}
  {s t : CertiLean.Runtime.State} {m : Memory.State} {ghost : MpzGhost}
  {op : Op} {cls : Classes} {gives : ForeignAnswers}

/-- Which additional fields are needed for a process call. -/
structure Enabled (need : RouteConfig) (strings : Prop) : Prop where
  releases : need.drops = true
  arrays : need.arrays = true
  scalars : need.scalars = true
  tags : need.tags = true
  handles : need.handles = true
  reads : strings

/-- Every source root is in the same argument position after erasure. -/
theorem root {root : SourceValue} {vs words} (args : Args op vs root)
    (related : w.ArgumentsRelation (presentBy (row op).dropped vs) words) :
    ∃ word, root? op words = some word ∧ w.ValueRelation root word := by
  cases op with
  | spawn =>
    obtain ⟨_, rfl⟩ := args
    change w.ArgumentsRelation [root] words at related
    rcases related with _ | ⟨one, _ | _⟩
    exact ⟨_, rfl, one⟩
  | takeStdin | wait =>
    obtain ⟨cfg, _, rfl⟩ := args
    change w.ArgumentsRelation [cfg, root] words at related
    rcases related with _ | ⟨_, _ | ⟨one, _ | _⟩⟩
    exact ⟨_, rfl, one⟩

/-- The argument layout in memory supplies all source observations.
The file and process classes are checked at the stored handle. -/
theorem observe (enabled : Enabled need strings) (rel : AllocationStateRelation ids reserved w s m)
    (tied : RouteTie need code strings ghost initial w s m)
    {v word input} (read : Reads s v input op) (related : w.ValueRelation v word) :
    observes ghost m word input op := by
  have arrays := tied.reads enabled.arrays
  cases op with
  | spawn =>
    exact ⟨read.1, ForeignCalls.spells rel tied.mpz.2 spawnShape
      ⟨fun _ => (arrays.2 enabled.reads).1, fun _ => arrays.1,
        (fun absent => nomatch absent), fun _ => tied.scalarHeap enabled.scalars⟩
      read.1 read.2 related⟩
  | wait =>
    obtain ⟨_, path, handle⟩ := read
    obtain ⟨_, load, target⟩ := Nested.load rel arrays.1 path related
    exact ⟨_, load, ForeignCalls.readsParam (p := .handle false) rel tied.mpz.2
      (fun _ => ⟨tied.others enabled.tags, tied.externals enabled.handles⟩)
      (fun h => nomatch h) ⟨nofun, nofun, nofun, nofun⟩ handle target⟩
  | takeStdin => trivial

/-- A transition chooses one reply. Its entire C part preserves the tie,
including the counts of existing pipes, errors and process handles. -/
theorem refines {focus : Block → Prop} (framed : ghost.Framed) [ghost.headed.Route initial]
    (enabled : Enabled need strings) {vs result}
    (step : (table cls gives).Step op vs s t result) :
    EntryRefines (WithCounts 0 (FixedTask.Tie focus need code strings ghost.headed initial)) ids
      (entry cls gives op) ghost.headed (presentBy (row op).dropped vs) s t result := by
  obtain ⟨v, input, x, args, allowed, read, run⟩ := step
  refine EntryRefines.of_part (part := part op input x) ⟨input, x, allowed, rfl⟩ ?_
  intro reserved w m words rel tied live related
  obtain ⟨word, atRoot, target⟩ := root args related
  have seen := observe enabled rel tied.2.1 read target
  obtain ⟨⟨r, out, made⟩, each⟩ := Nested.output ((FixedTask.holds focus).laws (ForeignCalls.laws framed))
    (FixedTask.releases framed enabled.releases) rel tied live
    (tied.2.1.reads enabled.arrays).1 run target
  have call : part op input x ghost.headed words m r out := ⟨word, atRoot, seen, made⟩
  refine ⟨⟨r, out, ⟨input, x, allowed, call⟩, call⟩, ?_⟩
  rintro result final ⟨_, _, atRoot', _, output⟩
  cases Option.some.inj (atRoot.symm.trans atRoot')
  exact each result final output

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
