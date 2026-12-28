/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.IOPublication
import all Lean.Compiler.LCNF.Basic

/-! # Foreign answers required by a module initializer

The size of a request can be visible at the beginning of the generated
initializer. Extract the actual call from an execution, with its answer
and all permitted interleavings. Nothing here grants an answer.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime CertiLean.Source.Model

/-- A literal size immediately passed to the indicated function. -/
def Requests (code : Code .impure) (fn : Name) (size : UInt64) : Prop :=
  match code with
  | .let d (.let c _) =>
    d.value = .lit (.usize size) ∧ c.value = .fap fn #[.fvar d.fvarId, .erased]
  | _ => False

/-- Execution of the prefix makes the full application at the size
just written to the local, with the second argument erased. -/
theorem Requests.call {p : Primitives} {joins : JoinEnv} {s : State} {code : Code .impure}
    {result : ExecResult (model p)} {fn : Name} {size : UInt64}
    (request : Requests code fn size)
    (literal : p.literal = LiteralEvaluation RuntimeLimits.lean64)
    (ran : Exec (model p) joins s code result) :
    ∃ x t v, p.call fn [.scalar (.usize size), .erased] (s.write x (.scalar (.usize size))) t v := by
  cases code <;> try contradiction
  rename_i d next
  cases next <;> try contradiction
  rename_i c tail
  obtain ⟨sizeLit, invoke⟩ := request
  obtain ⟨u, n, lit, rest⟩ := (Exec.let_iff ..).mp ran
  rw [sizeLit] at lit
  have evaluated := lit.literal_inv
  change p.literal _ _ _ _ at evaluated
  rw [literal] at evaluated
  cases evaluated
  obtain ⟨t, v, call, -⟩ := (Exec.let_iff ..).mp rest
  rw [invoke] at call
  cases call with
  | fullApply args called =>
    have same := args.values_eq (.cons (.fvar (read_write_same s d.fvarId _)) (.cons .erased .nil))
    rw [same] at called
    exact ⟨d.fvarId, t, v, called⟩

/-- The actual table operation must be used when the requested foreign
name is neither a local function nor one of the warm roots. -/
theorem Requests.step {calls : List (Decl .impure)} {stored : Name → Option Value}
    {gives : ForeignAnswers} {small : Bool} {g : GlobalInfo}
    {joins : JoinEnv} {s : State} {code : Code .impure}
    {result : ExecResult
      (model (((routePrims (.tables gives) small).withWarmCells stored).closeCallsAt g calls))}
    {op : ForeignOp} {size : UInt64}
    (request : Requests code op.1.name size)
    (outside : ∀ d ∈ calls, d.name ≠ op.1.name)
    (uncached : stored op.1.name = none)
    (ran : Exec
      (model (((routePrims (.tables gives) small).withWarmCells stored).closeCallsAt g calls))
      joins s code result) :
    ∃ x t v, (CallFamily.foreign op).Step gives () [.scalar (.usize size), .erased]
      (s.write x (.scalar (.usize size))) t v := by
  obtain ⟨x, t, v, call⟩ := request.call rfl ran
  let p := (routePrims (.tables gives) small).withWarmCells stored
  have ext : p.call op.1.name _ _ t v :=
    Source.prim_of_closedCall_outside (rt := model (p.withPartialApply g))
      (prim := p.call) (enter := enter) (leave := leave) outside call
  unfold p at ext
  rw [Primitives.withWarmCells_call_other uncached] at ext
  exact ⟨x, t, v, FamilyOp.step_of_withTables (p := primsAt small) ⟨.foreign op, ()⟩ rfl
    (fun _ _ _ _ h => ((CallFamily.foreign op).name_outside ()).1 (Prim.mem_primNames h)) ext⟩

/-- With only a scalar and the world parameter, a successful or failing
call consumes a typed answer at precisely that scalar. -/
theorem answer {gives : ForeignAnswers} {op : ForeignOp} {size : UInt64}
    {count : Nat} {s t : State} {v : Value}
    (params : op.1.params = [.scalar .usize count, .erased])
    (step : (CallFamily.foreign op).Step gives () [.scalar (.usize size), .erased] s t v) :
    ∃ x, gives.has op.1 [.scalar (.usize size)] x ∧
      op.1.result.Has op.1.strings x ∧ op.1.Narrow [.scalar (.usize size)] x ∧ x.Fits := by
  obtain ⟨x, _, ⟨_, own, _⟩, args, _⟩ := CallFamily.Step.beside (kind := .foreign op) step
  rw [args] at own
  obtain ⟨_, inputs, x, _, _, _, reads, typed, ⟨given, narrow⟩, fits, _⟩ := own
  rw [params] at reads
  obtain ⟨a, rest, first, _, y, ys, _, input, ⟨n, _, same, ySame⟩, _, _, _, _, _, nil⟩ := reads
  cases first
  cases nil
  rw [ySame, ← show Answer.scalar (.usize size) = _ from
    congrArg (fun w => Answer.scalar w) (Value.scalar.inj same)] at input
  rw [input] at given narrow
  exact ⟨x, given, typed, narrow, fits⟩

end CertiLean.EndToEnd.IOPublication
