/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Path
public import CertiLean.Source.Claim.TableHeap
public import CertiLean.Tactic.Certify.Calls.Promise
import all CertiLean.Tactic.Certify.Fresh.Foreign

/-!
# Returning a mixture of retained fields and fresh objects

The ordinary foreign answer model can retain a top-level string. Here the
retained objects come from the actual fields of the argument. The existing
allocation contract still describes every new block of the answer.
-/

@[expose] public section

namespace CertiLean.Source.Model.Nested

open CertiLean.Runtime

/-- An answer with references to objects reached from one argument. -/
structure Result where
  paths : List (List Field)
  output : Answer

/-- A caller passes an owned root to the release after all retained fields
have been incremented. A borrowed root stays with the caller. -/
def owned (takes : Bool) (root : α) : List α := if takes then [root] else []

/-- Retain one reference per occurrence, release the old owner, and make
the answer. Repeated paths and paths to the same object are allowed. -/
def Result.Step (x : Result) (takes : Bool) (root : Value) (s t : State) (r : Value) : Prop :=
  x.output.boxed = true ∧ x.output.Fits ∧
    ∃ vs u v, Select s root x.paths vs ∧ (∀ i ∈ x.output.kept, i < vs.length) ∧
      Increments (x.output.kept.map (vs.getD · (.tagged 0))) s u ∧
      ForeignCall.Releases (owned takes root) u v ∧ x.output.run vs v = (t, r)

/-- The selected values are objects, with no default for a missing path. -/
theorem objects {vs : List Value} (all : allObjectValues vs) {i : Nat}
    (inside : i < vs.length) : (vs.getD i (.tagged 0)).IsObject := by
  simpa [List.getD, inside] using all vs[i] (List.getElem_mem inside)

/-- The result is boxed and only the table's standard heap operations
alter the initial state. In particular a join still sees all its locals. -/
theorem Result.Step.frame {x : Result} {takes root s t r} (h : x.Step takes root s t r) :
    r.IsObject ∧ (∀ f, t.read f = s.read f) ∧ s.TableStep t := by
  obtain ⟨boxed, _, vs, _, v, ⟨_, all⟩, bounds, raised, released, eq⟩ := h
  have obj := x.output.run_isObject (s := v) (fun i hi => objects all (bounds i hi)) boxed
  have made := x.output.frame vs v
  rw [eq] at obj made
  exact ⟨obj, fun f => (made.1 f).trans ((released.frame.1 f).trans (raised.reads f)),
    .trans raised.tableStep (.trans released.frame.2 made.2)⟩

end CertiLean.Source.Model.Nested

namespace CertiLean.CompCert.V318.Concrete.Runtime.Nested

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall Shape)
open CertiLean.Source.Model.Nested

/-- The references of the C answer, at the selected words. -/
def Output (x : Result) (takes : Bool) (ghost : MpzGhost) (root : Value)
    (m : Memory.State) (r : Value) (out : Memory.State) : Prop :=
  ∃ vs u v, x.paths.mapM (project m root) = some vs ∧
    Contract.IncrementWords (x.output.kept.map (vs.getD · (.long (taggedWord 0)))) m u ∧
    Contract.DecrementWords (owned takes root) u v ∧
    Contract.Returned ghost vs x.output v r out

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {w : BlockAllocation}
  {base : BlockAllocation} {s t : CertiLean.Runtime.State} {m : Memory.State} {ghost : MpzGhost}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- A list of retained fields keeps its multiplicities under the embedding. -/
private theorem retainList {vs : List SourceValue} {ws : List Value}
    (h : w.ArgumentsRelation vs ws) (is : List Nat) :
    w.ArgumentsRelation (is.map (vs.getD · (.tagged 0)))
      (is.map (ws.getD · (.long (taggedWord 0)))) := by
  induction is with
  | nil => exact .nil
  | cons i _ ih => exact .cons (ForeignCalls.argumentAt h i) ih

/-- Each possible allocation of the result refines the same source transition.
Only argument projections and reference counts need to be deterministic. -/
theorem output [route : ghost.Route base] (law : ForeignCalls.Laws ghost base fresh good)
    (release : ReleasesObjects (WithCounts 0 good))
    (rel : AllocationStateRelation ids reserved w s m)
    (held : WithCounts 0 good w s m) (live : ∀ b, reserved b → m.validBlock b)
    (arrays : @Tactic.Certify.ArrayCall.ArrayTieAt .constant (fun _ => .uncounted) w s m)
    {x : Result} {takes root r word} (step : x.Step takes root s t r)
    (related : w.ValueRelation root word) :
    EachSteps (WithCounts 0 good) ids reserved w m t r (Output x takes ghost word m) := by
  obtain ⟨_, fits, vs, _, _, ⟨paths, all⟩, bounds, inc, drop, eq⟩ := step
  obtain ⟨ws, hits, paired⟩ := select rel arrays paths related
  have shares : ForeignCalls.Shares w vs ws x.output.kept := fun i inside =>
    ⟨objects all (bounds i inside), ForeignCalls.argumentAt paired i⟩
  obtain ⟨u, raised, first⟩ := ForeignCalls.retain law.table.increment inc rel held
    (retainList paired x.output.kept)
  have ownership : w.ArgumentsRelation (owned takes root) (owned takes word) := by
    cases takes
    · exact .nil
    · exact .cons related .nil
  obtain ⟨v, released, second⟩ := ForeignCalls.release release drop first.relation first.tied ownership
  have both := first.trans second
  obtain ⟨target, out, _, returned, _⟩ :=
    Contract.exists_builds (args := ws) (fun _ => 0) route.framed x.output
      (ForeignCalls.roomy law both.relation both.tied.2) fits fun i hi =>
        Tactic.Certify.PromiseCall.isWord (shares i hi).1 (shares i hi).2
  refine ⟨⟨target, out, ws, u, v, hits, raised, released, returned⟩, ?_⟩
  rintro result later ⟨_, _, _, hits', raised', released', made⟩
  cases Option.some.inj (hits.symm.trans hits')
  cases raised.functional raised'
  cases released.functional released'
  obtain ⟨last, steps, value⟩ := ForeignCalls.returns law both.relation both.tied
    (fun b h => both.frame.validBlock (live b h)) shares fits made
  rw [eq] at steps value
  exact ⟨last, both.trans steps, value⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Nested
