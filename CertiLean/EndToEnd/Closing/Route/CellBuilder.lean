import CertiLean.EndToEnd.Closing.Route.RunCells

/-! # Initializers that build closures from static objects -/

namespace CertiLean.EndToEnd.CellBuilder

open Lean Lean.Compiler.LCNF CertiLean.Runtime CertiLean.Source Readback
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit)

open CellReplay (machineAt stepsAt)

/-- Run local helpers, primitives and published reads at the builder's actual global arities. -/
abbrev steps (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) :=
  stepsAt u g stored (CellReplay.invokeAt u g stored u.calls.length)

/-- Check fixed arguments against the actual target's arity before allocating a closure. -/
def assign (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) (s : State)
    (rhs : LetValue .impure) : Option (State × Value) :=
  match rhs with
  | .pap f args => do
    let vs ← evalArgs? (machineAt u g stored) s args.toList
    let n ← g.functionArity f
    if vs.length < n ∧ vs.all CellReplay.objectSlot = true then
      some (s.allocateClosure f n vs)
    else none
  | _ => evalLet? (steps u g stored) s rhs

variable {u : CellUnit} {g : GlobalInfo} {stored : Name → Option Value}

/-- The recorded arity, captures and allocation yield the partial application step. -/
theorem assign_sound {s t : State} {rhs : LetValue .impure} {v : Value} {ty : Expr}
    (h : assign u g stored s rhs = some (t, v)) :
    EvalLet (machineAt u g stored) s ty rhs t v := by
  unfold assign at h
  split at h
  · obtain ⟨vs, args, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n, arity, step⟩ := Option.bind_eq_some_iff.mp rest
    split at step <;> try contradiction
    rename_i ok
    cases step
    refine .partialApply (evalArgs?_sound args) (closurePartialApply_iff.mpr
      ⟨n, arity, ok.1, ?_, rfl, rfl⟩)
    intro v mem
    have slot := List.all_eq_true.mp ok.2 v mem
    cases v <;> first | trivial | contradiction
  · apply evalLet?_sound (rt := machineAt u g stored) (c := (machineAt u g stored).call)
      (σ := steps u g stored) (fun _ _ _ _ a => Model.literal?_iff.mp a)
      (fun _ _ _ _ _ a => CellReplay.invokeAt_sound u.calls.length a)
    cases rhs <;> first | exact h | rename_i impossible; exact False.elim (impossible _ _ rfl)

/-- Replay with the certified arities, without invoking any closure bodies. -/
def run (u : CellUnit) (g : GlobalInfo) (stored : Name → Option Value) :
    State → Code .impure → Option (State × Value) :=
  CellReplay.pathWith u.smallTags (fun s d => assign u g stored s d.value) 256

/-- The builder returns under the same source model as its counted module. -/
theorem run_sound {s t : State} {v : Value} {code : Code .impure}
    (h : run u g stored s code = some (t, v)) :
    Exec (machineAt u g stored) .empty s code (.returned v t) :=
  CellReplay.pathWith_sound (u := u) (g := g) (stored := stored)
    (step := fun s d => assign u g stored s d.value) (fun _ _ _ _ => assign_sound) h

/-- Check that the original objects remain persistent and that the fixed argument
count of every new closure fits the field used by the persistence walk. -/
def markable (start : Nat) (s : State) : Bool :=
  (List.range start).all (fun a => CellReplay.persistent s (.heap a)) &&
  (List.range s.next).all fun a => (s.heap a).all fun o =>
    match o.payload with
    | .closure _ _ vs => decide (vs.length < 2 ^ 16)
    | _ => true

/-- The old part of the source heap is still persistent. -/
theorem old {start : Nat} {s : State} (ok : markable start s = true) :
    ∀ a, a < start → s.Persistent (.heap a) :=
  fun _ below => CellReplay.persistent_sound (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp ok).1 _ (List.mem_range.mpr below))

open CertiLean.CompCert.V318.Concrete.Runtime (RouteConfig)

/-- Every counted object in a checked final state is new and markable. -/
theorem marks {start : Nat} {s : State} {need : RouteConfig} {vs : List Value}
    (all : need.MarksAll) (ok : markable start s = true)
    (below : ∀ ⦃a o⦄, s.heap a = some o → a < s.next) : need.MarksFrom start vs s := by
  intro a o _ found counted
  refine ⟨Nat.not_lt.mp fun h => ?_, ?_⟩
  · obtain ⟨_, lookup, frozen⟩ := old ok a h a rfl
    cases found.symm.trans lookup
    exact counted frozen
  · cases payload : o.payload with
    | closure =>
      have size := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 a
        (List.mem_range.mpr (below found))
      exact ⟨all.2.2, by simpa [found, payload] using size⟩
    | array => exact all.1
    | scalarArray | string => exact all.2.1
    | _ => trivial

/-- Replay each unit at its own arities, validating the state before publication. -/
def evaluate (start : Nat) (arities : CellUnit → GlobalInfo) : CellReplay.Evaluator :=
  fun unit table state => do
    let (last, v) ← run unit (arities unit) table state unit.code
    if markable start last then some (last, v) else none

end CertiLean.EndToEnd.CellBuilder
