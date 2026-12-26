/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Route.CellFields
import CertiLean.EndToEnd.Closing.Route.CellHeap
import CertiLean.EndToEnd.Closing.Route.CellTable

/-! # Jumps and object updates in source initializer runs

The local state operations are independent of the handler for external calls.
A jump reads every argument before binding any parameter, as required by `Exec.jump`.
-/

namespace CertiLean.EndToEnd.CellReplay

open Lean Lean.Compiler.LCNF CertiLean.Runtime
open CertiLean.Source Readback
open Stored

/-- Evaluate a local or an erased argument with the ordinary source rules. -/
private abbrev locals := model Model.prims

/-- Changing the available primitive calls does not change local argument reads. -/
private theorem localArg {p : Primitives} {s : State} {a : Arg .impure} {v : Value}
    (h : evalArg? locals s a = some v) : EvalArg (model p) s a v := by
  cases a with
  | erased => cases h; exact .erased
  | fvar => exact .fvar h
  | type _ impossible => cases impossible

/-- Local arguments have the same values for every initializer machine. -/
private theorem localArgs {p : Primitives} {s : State} {as : List (Arg .impure)}
    {vs : List Value} (h : evalArgs? locals s as = some vs) :
    EvalArgs (model p) s as vs := by
  induction as generalizing vs with
  | nil => cases h; exact .nil
  | cons a as ih =>
    simp only [evalArgs?] at h
    split at h <;> try contradiction
    rename_i v vs' read args
    cases h
    exact .cons (localArg read) (ih args)

variable {σ : Type} [Stored σ]

/-- Bind the parameters of a join point or of a helper to its arguments, in order. -/
def bind : List (Param .impure) → List Value → σ → Option σ
  | [], [], s => some s
  | p :: ps, v :: vs, s => bind ps vs (write s p.fvarId v)
  | _, _, _ => none

/-- The bound state represents the state of the source semantics, for every runtime model of these primitives. -/
theorem bind_sound {p : Primitives} {ps : List (Param .impure)} {vs : List Value} {s t : σ}
    (h : bind ps vs s = some t) : bindParams (model p) ps vs (view s) = some (view t) := by
  induction ps generalizing s vs with
  | nil =>
    cases vs with
    | nil => cases h; rfl
    | cons => contradiction
  | cons _ _ ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      have rest := ih h
      rw [view_write] at rest
      exact rest

/-- Follow a jump only when the target is in scope and the arities agree. -/
def jump (joins : JoinEnv) (s : σ) (x : FVarId) (args : Array (Arg .impure)) :
    Option (σ × Code .impure) := do
  let target ← joins x
  let vs ← evalArgs? locals (view s) args.toList
  let t ← bind target.params.toList vs s
  return (t, target.value)

/-- A returning target body completes the jump at the original environment. -/
theorem jump_sound {p : Primitives} {joins : JoinEnv} {s t : σ} {x : FVarId}
    {args : Array (Arg .impure)} {code : Code .impure} {r : ExecResult (model p)}
    (h : jump joins s x args = some (t, code)) (body : Exec (model p) joins (view t) code r) :
    Exec (model p) joins (view s) (.jmp x args) r := by
  obtain ⟨d, found, more⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vs, read, more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_, bound, answer⟩ := Option.bind_eq_some_iff.mp more
  cases answer
  exact .jump found (localArgs read) (bind_sound bound) body

/-- Check the destination constructor, field bound and object representation before updating. -/
def putField (s : State) (x : FVarId) (i : Nat) (a : Arg .impure) : Option State := do
  let .heap ptr ← s.read x | none
  let o ← s.heap ptr
  let .constructor vs _ _ := o.payload | none
  let v ← evalArg? locals s a
  if i < vs.length ∧ objectSlot v = true then
    some (s.replaceObject ptr (o.withObjectField i v))
  else none

/-- A successful update supplies the three premises of the source object setter. -/
theorem putField_sound {s t : State} {x : FVarId} {i : Nat} {a : Arg .impure}
    {p : Primitives} (h : putField s x i a = some t) :
    ∃ obj v, s.read x = some obj ∧ EvalArg (model p) s a v ∧ ObjectSet obj i v s t := by
  obtain ⟨_, read, rest⟩ := Option.bind_eq_some_iff.mp h
  split at rest <;> try contradiction
  obtain ⟨o, found, rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i fields words bytes payload
  obtain ⟨v, arg, answer⟩ := Option.bind_eq_some_iff.mp rest
  split at answer <;> try contradiction
  rename_i ok
  cases answer
  refine ⟨_, v, read, localArg arg, .constructor found payload ok.1 ?_⟩
  have good := ok.2
  cases v <;> first | trivial | contradiction

end CertiLean.EndToEnd.CellReplay
