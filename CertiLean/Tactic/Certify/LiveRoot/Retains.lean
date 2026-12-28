/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Blocked
import all Lean.Compiler.LCNF.Basic

/-! # Preserving a persistent receiver across ordinary values and calls -/

@[expose] public section

namespace CertiLean.EndToEnd.LiveRoot

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime CertiLean.Source.Model

variable {gives : ForeignAnswers} {small : Bool} {stored : Name → Option Value}
  {app : Value → List Value → State → State → Value → Prop}
  {g : GlobalInfo} {calls : List (Decl .impure)} {x : FVarId}
  {d : LetDecl .impure} {next : Code .impure}

local notation "sched" => scheduled gives small stored g calls app

/-- The original state, and each allocation at its frontier, preserve
both a lookup of the local and persistence below the new frontier. -/
def Retains (q : Primitives) (step : LetValue .impure) : Prop :=
  ∀ {s t : State} {ty : Expr} {out : Value}, EvalLet (model q) s ty step t out →
    s.KeepsBelow t ∧ ∀ x, t.read x = s.read x

/-- A literal can allocate an object without altering other objects. -/
theorem Retains.literal {l : LitValue} : Retains sched (.lit l) := by
  intro s t ty v step
  have evaluated := step.literal_inv
  change LiteralEvaluation RuntimeLimits.lean64 _ _ _ _ at evaluated
  exact ⟨prims_keepsUncounted.literal evaluated, fun _ => by cases evaluated <;> rfl⟩

/-- Separate argument evaluation from closure creation. -/
private theorem partialStep {rt : RuntimeModel} {s t : rt.State} {name : Name}
    {args : Array (Arg .impure)} {ty : Expr} {v : rt.Value}
    (step : EvalLet rt s ty (.pap name args) t v) :
    ∃ vs, rt.partialApply name vs s t v := by
  cases step with
  | partialApply _ made => exact ⟨_, made⟩

/-- Invert the constructor step at any runtime model. -/
private theorem ctorStep {rt : RuntimeModel} {s t : rt.State} {info : CtorInfo}
    {args : Array (Arg .impure)} {ty : Expr} {v : rt.Value}
    (step : EvalLet rt s ty (.ctor info args) t v) :
    ∃ vs, rt.allocCtor info vs s t v := by
  cases step with
  | constructor _ made => exact ⟨_, made⟩

/-- A partial application only allocates the closure. -/
theorem Retains.partial {name : Name} {args : Array (Arg .impure)} :
    Retains sched (.pap name args) := by
  intro s t ty v step
  obtain ⟨_, made⟩ := partialStep step
  obtain ⟨_, _, _, _, rfl, _⟩ := closurePartialApply_iff.mp made
  exact ⟨State.allocate_keepsBelow _ (HeapObject.initialClosure _ _ _), fun _ => rfl⟩

/-- Constructing an immediate or a heap constructor preserves the receiver. -/
theorem Retains.constructor {info : CtorInfo} {args : Array (Arg .impure)} :
    Retains sched (.ctor info args) := by
  intro s t ty v step
  obtain ⟨_, made⟩ := ctorStep step
  change ConstructorAllocation _ _ _ _ _ at made
  unfold ConstructorAllocation at made
  split at made
  · rw [made.1]
    exact ⟨State.keepsBelow_refl _, fun _ => rfl⟩
  · have eq : (s.allocateConstructor _ _).1 = t := congrArg Prod.fst made
    rw [← eq]
    exact ⟨fun bounded => ⟨State.allocate_heapBelowNext _ _ bounded,
      State.allocateConstructor_keepsUncounted bounded⟩, fun _ => rfl⟩

/-- Calls other than runtime tables keep the caller's locals. Their
nested calls, including table steps, preserve uncounted objects. -/
theorem Retains.call {name : Name} {args : Array (Arg .impure)}
    (free : ∀ d ∈ calls, ∀ body, d.value = .code body → DelFree body)
    (outside : name ∉ Primitives.tableNames) :
    Retains (scheduled gives small stored g calls prims.applyClosure) (.fap name args) := by
  intro s t ty v step
  have keeps : Primitives.KeepsUncounted (scheduled gives small stored g calls prims.applyClosure) :=
    ((((prims_keepsUncounted.withSmallTags small).withTables gives).withWarmCells stored).withPartialApply g).closedCall free
  obtain ⟨_, _, called⟩ := invoked step
  refine ⟨keeps.call called, fun x => ?_⟩
  let q := (routePrims (.tables gives) small).withWarmCells stored
  rcases Source.closedCall_cases (rt := model (q.withPartialApply g))
      (P := calls) (prim := q.call) (enter := enter) (leave := leave) called with
    ext | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · unfold q at ext
    cases found : stored name with
    | some y =>
      rw [Primitives.withWarmCells_call_stored found] at ext
      cases ext
      rfl
    | none =>
      rw [Primitives.withWarmCells_call_other found] at ext
      have base := Primitives.call_of_notMem_tableNames (p := primsAt small) (gives := gives)
        outside ext
      exact congrFun (prim?_locals (prim?_iff.mpr base)) x
  · rfl

/-- Sequence a preserving value before a blocked operation. -/
theorem Blocked.before (away : x.name ≠ d.fvarId.name) (keeps : Retains sched d.value)
    (blocked : Blocked sched x next) : Blocked sched x (.let d next) := by
  intro joins s v r bounded persistent read ran
  obtain ⟨t, y, step, rest⟩ := (Exec.let_iff ..).mp ran
  obtain ⟨frame, locals⟩ := keeps step
  obtain ⟨below, held⟩ := frame bounded
  have looked := (State.read_write_of_name_ne t d.fvarId x y away).trans ((locals x).trans read)
  exact blocked (s := t.write d.fvarId y) below (persistent.of_keeps held) looked rest

end CertiLean.EndToEnd.LiveRoot
