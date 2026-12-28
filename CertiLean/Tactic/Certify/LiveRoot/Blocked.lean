/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Scheduled
public import CertiLean.Simulation.Concrete.Heap.Covered.Keeping
import all Lean.Compiler.LCNF.Basic

/-! # Prefixes which dispatch a reference operation on a persistent global

A stored read supplies a persistent value. A prefix of ordinary lets
and increments can keep that local even while allocating new objects.
The following statements concern source executions, not refinements
whose returning-run hypothesis could be vacuous.
-/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime CertiLean.Source.Model

/-- Execution cannot reach a result when local `x` holds a persistent value. -/
def Blocked (p : Primitives) (x : FVarId) (body : Code .impure) : Prop :=
  ∀ {joins : JoinEnv} {s : State} {v : Value} {r : ExecResult (model p)},
    s.HeapBelowNext → s.Persistent v → s.read x = some v → ¬ Exec (model p) joins s body r

variable {gives : ForeignAnswers} {small : Bool} {stored : Name → Option Value}
  {app : Value → List Value → State → State → Value → Prop}
  {g : GlobalInfo} {calls : List (Decl .impure)} {x : FVarId}
  {d : LetDecl .impure} {next : Code .impure}

local notation "p" => scheduled gives small stored g calls app

/-- Invert a saturated application before specializing the model. -/
theorem invoked {rt : RuntimeModel} {s t : rt.State} {name : Name}
    {as : Array (Arg .impure)} {v : rt.Value} {ty : Expr}
    (step : EvalLet rt s ty (.fap name as) t v) :
    ∃ vs, EvalArgs rt s as.toList vs ∧ rt.call name vs s t v := by
  cases step with
  | fullApply args called => exact ⟨_, args, called⟩

/-- The third argument is the only one needed to identify the receiver. -/
private theorem receiver {rt : RuntimeModel} {s : rt.State} {x : FVarId} {v : rt.Value}
    {arg : Arg .impure} {vs : List rt.Value}
    (args : EvalArgs rt s [.erased, .erased, .fvar x, arg, .erased] vs)
    (read : rt.read s x = some v) : ∃ a b y w, vs = [a, b, v, y, w] := by
  cases args with | cons _ args =>
  cases args with | cons _ args =>
  cases args with | cons receiver args =>
  cases args with | cons _ args =>
  cases args with | cons _ args =>
  cases args
  cases Option.some.inj (receiver.fvar_read.symm.trans read)
  exact ⟨_, _, _, _, rfl⟩

/-- Read the exact warm slot without any hypothesis on its stored value. -/
theorem Blocked.read {name : Name} {v : Value}
    (read : d.value = .fap name #[]) (has : stored name = some v)
    (outside : ∀ d ∈ calls, d.name ≠ name)
    (blocked : Blocked p d.fvarId next)
    {joins : JoinEnv} {s : State} {r : ExecResult (model p)} (bounded : s.HeapBelowNext) :
    ¬ Exec (model p) joins s (.let d next) r := by
  intro ran
  obtain ⟨t, y, step, rest⟩ := (Exec.let_iff ..).mp ran
  change EvalLet (model p) s d.type d.value t y at step
  rw [read] at step
  obtain ⟨_, args, called⟩ := invoked step
  let q := (routePrims (.tables gives) small).withWarmCells stored
  have ext : q.call name _ s t y :=
    Source.prim_of_closedCall_outside (rt := model ((q.withApplyClosure app).withPartialApply g))
      (prim := q.call) (enter := enter) (leave := leave) outside called
  unfold q at ext
  rw [Primitives.withWarmCells_call_stored has] at ext
  cases ext with
  | read _ persistent =>
    exact blocked (s := s.write d.fvarId y) bounded persistent (read_write_same ..) rest

/-- The argument in the receiver position is the persistent local. -/
theorem Blocked.get
    (outside : ∀ d ∈ calls, d.name ≠ RefOp.get.name)
    (get : d.value = .fap RefOp.get.name #[.erased, .erased, .fvar x, .erased]) :
    Blocked p x (.let d next) := by
  intro joins s v r bounded persistent read ran
  obtain ⟨t, y, step, -⟩ := (Exec.let_iff ..).mp ran
  change EvalLet (model p) s d.type d.value t y at step
  rw [get] at step
  obtain ⟨_, args, called⟩ := invoked step
  have same := args.values_eq (.cons .erased
    (.cons .erased (.cons (.fvar read) (.cons .erased .nil))))
  rw [same] at called
  exact no_get_call (app := app) (g := g) (small := small) (stored := stored) (gives := gives)
    outside bounded persistent called

/-- No update value permits an exchange on this receiver. -/
theorem Blocked.swap {arg : Arg .impure}
    (outside : ∀ d ∈ calls, d.name ≠ RefOp.swap.name)
    (swap : d.value = .fap RefOp.swap.name #[.erased, .erased, .fvar x, arg, .erased]) :
    Blocked p x (.let d next) := by
  intro joins s v r bounded persistent read ran
  obtain ⟨t, y, step, -⟩ := (Exec.let_iff ..).mp ran
  change EvalLet (model p) s d.type d.value t y at step
  rw [swap] at step
  obtain ⟨_, args, called⟩ := invoked step
  obtain ⟨_, _, _, _, eq⟩ := receiver args read
  rw [eq] at called
  exact no_swap_call (app := app) (g := g) (small := small) (stored := stored) (gives := gives)
    outside bounded persistent called

/-- Incrementing an alias cannot make a persistent object counted. -/
theorem Blocked.increment {id : FVarId} {count : Nat} {check keep : Bool}
    (blocked : Blocked p x next) : Blocked p x (.inc id count check keep next) := by
  intro joins s v r bounded persistent read ran
  obtain ⟨_, t, _, inc, rest⟩ := (Exec.increment_iff ..).mp ran
  change Increment _ _ _ _ s t at inc
  have below : t.HeapBelowNext := by
    cases inc with
    | persistent | taggedChecked => exact bounded
    | heap lookup => exact State.replaceObject_heapBelowNext _ _ _ _ bounded lookup
  exact blocked below (persistent.of_keeps inc.keepsUncounted)
    ((Increment.preserves_read _ _ _ _ _ _ inc x).trans read) rest

end CertiLean.EndToEnd.LiveRoot
