/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Replay.Step
public import CertiLean.Program.InitMem.Indexed
public import CertiLean.Source.Decide

import all CertiLean.Contract.Replay.Step

/-!
# Checked execution of a closed Clight call

Replay lifts certified steps to a whole call, with either single-step or batched fuel.
A successful result covers all caller continuations in the same entry memory.
`decide_eq_of_checkRounds` combines one successful replay with a total correctness claim for every
input to prove the value of the decision that the replayed function computes, and `of_checkRounds`
proves the proposition when the replay returns the value of `true`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Replay

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.Source.Claim

variable {p : CheckedProgram} {r : Runtime.Interface}

local notation "M" => clightModel p r
local notation "Q" => ClightSemantics.State M

private def terminal : Q → Option Value
  | .returning v .stop _ => some v
  | _ => none

/-- Replay at most `fuel` transitions, accepting only at the outer return. -/
@[no_expose] def run (handler : Handler r) : Nat → Q → Option Value
  | 0, q => terminal q
  | n+1, q => match terminal q with
    | some v => some v
    | none => (next handler q).bind fun s => run handler n s.val

private theorem beforeReturn {q : Q} {k : Continuation M} (call : k.IsCall)
    (hn : terminal q = none) (v : Value) (m : Memory.State) :
    q.rebase k ≠ .returning v k m := by
  intro e
  cases q with
  | returning _ c _ =>
    have hc : c.rebase k = k := (State.returning.inj e).2.1
    have hk := Continuation.isCall_of_rebase (hc.symm ▸ call : (c.rebase k).IsCall)
    cases c with
    | stop => contradiction
    | call => exact Continuation.call_rebase_ne _ _ _ _ _ hc
    | _ => exact hk.elim
  | _ => contradiction

/-- Replay once at `stop`. Each successor commutes with placing the call in any
caller, and every actual step before the outer return is such a successor. -/
private theorem run_sound {handler : Handler r} {fuel : Nat} {q : Q} {v : Value}
    (h : run handler fuel q = some v) (f : Clight.Function) (x : ClightCall p r)
    (call : x.continuation.IsCall) :
    (clightSystem p r f).Halts x (q.rebase x.continuation) ∧
      ∀ y, (clightSystem p r f).Ends x (q.rebase x.continuation) y → y = v := by
  have base := Continuation.callContinuation_of_isCall call
  suffices final : ∀ q v, terminal (p := p) (r := r) q = some v →
      (clightSystem p r f).Halts x (q.rebase x.continuation) ∧
        ∀ y, (clightSystem p r f).Ends x (q.rebase x.continuation) y → y = v by
    induction fuel generalizing q with
    | zero => exact final _ _ h
    | succ n ih =>
      rw [run] at h
      split at h
      · next w he => exact final _ _ (he.trans h)
      · next hn =>
        obtain ⟨⟨s, hs⟩, _, tail⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨halts, value⟩ := ih tail
        have unique {t s'} (step : Step M (Clight1FunctionEntry p r)
            (q.rebase x.continuation) t s') : s' = s.rebase x.continuation := by
          obtain ⟨_, step', rfl⟩ := Step.unrebase call (fun _ _ e => by
            cases e
            contradiction) step
          rw [hs.unique step']
        constructor
        · obtain ⟨t, step⟩ := hs.step
          refine .step ⟨_, t, Step.rebase call step⟩ ?_
          rintro q' ⟨_, step'⟩
          rw [unique step']
          exact halts
        · intro y e
          cases e with
          | final e =>
            obtain ⟨m, he⟩ := e
            rw [base] at he
            exact False.elim (beforeReturn call hn y m he)
          | step _ step e =>
            obtain ⟨t, step⟩ := step
            rw [unique step] at e
            exact value y e
  intro q v hq
  unfold terminal at hq
  split at hq
  · next w m =>
    cases hq
    refine ⟨.final ⟨m, by rw [base]; rfl⟩, ?_⟩
    intro y e
    cases e with
    | final e =>
      obtain ⟨m', he⟩ := e
      rw [base] at he
      cases he
      rfl
    | step hn _ _ => exact False.elim (hn v ⟨m, by rw [base]; rfl⟩)
  · contradiction

/-- The memory used at entry is explicit in the claim. A missing memory cannot
satisfy the execution check. -/
def inputsAt (p : CheckedProgram) (r : Runtime.Interface) (args : List Value)
    (start : Option Memory.State) : Inputs Unit (ClightCall p r) where
  Rep _ x := x.arguments = args ∧ x.memory = start.getD Memory.empty ∧ x.continuation.IsCall
  covers _ := ⟨⟨args, _, .stop⟩, rfl, rfl, trivial⟩

/-- A closed call from the checked program's initialized globals. -/
def inputs (p : CheckedProgram) (r : Runtime.Interface) (args : List Value) :=
  inputsAt p r args (Global.initialMemory p.input)

/-- Find the actual entry in the linked program. Keep it in the certificate so the
kernel also checks that it is the function selected from the recording. -/
def entry? (p : CheckedProgram) (id : Clight.Ident) : Option Clight.Function :=
  match lookupKey id.toNat p.input.definitions with
  | some (.function (.internal f)) => some f
  | _ => none

/--
Replay the call of the internal function at `id` of `p` on `args` from the entry memory
`start`, with an empty caller continuation, external calls answered by `handler`, and at most
`fuel` transitions. It returns the function and the value of the outer return, and `none` when
`id` names no internal function of `p`, when `start` is `none`, or when the checked steps do not
reach the outer return within `fuel` transitions.
-/
def checkFrom (start : Option Memory.State) (p : CheckedProgram) (handler : Handler r) (id : Clight.Ident)
    (args : List Value) (fuel : Nat) : Option (Clight.Function × Value) := do
  let f ← entry? p id
  let m ← start
  let v ← run (p := p) handler fuel (.calling (.internal f) args .stop m)
  return (f, v)

/-- `checkFrom` from the initial memory of the globals of `p` (`Global.initialMemory p.input`). -/
def check (p : CheckedProgram) (handler : Handler r) (id : Clight.Ident)
    (args : List Value) (fuel : Nat) :=
  checkFrom (Global.initialMemory p.input) p handler id args fuel

/-- Enter the next statement directly when the caller is resuming a sequence.
These forms only move the continuation and install the return value. -/
def expose : Q → Q
  | .returning v (.call x f l env (.sequence (.sequence a b) k)) m =>
    .executing f a (.sequence b k) l (setOptionalTemp x v env) m
  | .returning v (.call x f l env (.sequence a k)) m =>
    .executing f a k l (setOptionalTemp x v env) m
  | .executing f .skip (.sequence (.sequence a b) k) l env m =>
    .executing f a (.sequence b k) l env m
  | .executing f .skip (.sequence a k) l env m =>
    .executing f a k l env m
  | .executing f (.sequence a b) k l env m =>
    .executing f a (.sequence b k) l env m
  | q => q

/-- A property that propagates backwards through checked steps also propagates
through a statement boundary. In particular a nested call can keep the final
memory and its uniqueness proof while using the same rounds as the outer call. -/
theorem of_expose {P : Q → Prop} (back : ∀ {q q' : Q}, Next q q' → P q' → P q)
    {q : Q} (h : P (expose q)) : P q := by
  unfold expose at h
  split at h
  · exact back (internalStep id .returnState)
      (back (internalStep id .skipSequence) (back (internalStep id .sequence) h))
  · exact back (internalStep id .returnState) (back (internalStep id .skipSequence) h)
  · exact back (internalStep id .skipSequence) (back (internalStep id .sequence) h)
  · exact back (internalStep id .skipSequence) h
  · exact back (internalStep id .sequence) h
  · exact h

/-- Expand the bookkeeping at a statement boundary into zero to three ordinary
Clight transitions. The single-step checker computes exactly the exposed state. -/
private theorem expose_sound (handler : Handler r) (q : Q) (n : Nat) :
    ∃ k, n ≤ k ∧ k ≤ n + 3 ∧ run handler k q = run handler n (expose q) := by
  unfold expose
  split
  · exact ⟨n + 3, by omega, Nat.le_refl _, rfl⟩
  · exact ⟨n + 2, by omega, by omega, rfl⟩
  · exact ⟨n + 2, by omega, by omega, rfl⟩
  · exact ⟨n + 1, by omega, by omega, rfl⟩
  · exact ⟨n + 1, by omega, by omega, rfl⟩
  · exact ⟨n, by omega, by omega, rfl⟩

/-- Each round handles a statement boundary and one ordinary checked transition.
An outer return still succeeds with no fuel left. -/
@[no_expose] def rounds (handler : Handler r) : Nat → Q → Option Value
  | 0, q => terminal q
  | n+1, q =>
    let s := expose q
    match terminal s with
    | some v => some v
    | none => (next handler s).bind fun t => rounds handler n t.val

/-- `rounds handler n q` with the reason when it gives no value, in one run: the value, or the
first round with no checked transition, counted from `i`, and the state there, or `none` when the
rounds run out first. -/
@[no_expose] def roundsOrStuck (handler : Handler r) : Nat → Nat → Q → Except (Option (Nat × Q)) Value
  | 0, _, q => match terminal q with
    | some v => .ok v
    | none => .error none
  | n+1, i, q =>
    let s := expose q
    match terminal s with
    | some v => .ok v
    | none => match next handler s with
      | none => .error (some (i, s))
      | some t => roundsOrStuck handler n (i + 1) t.val

/-- Any successful batch replay is also a single-step replay with at most four
transitions per round. All results therefore use the same Clight soundness proof. -/
theorem rounds_sound {handler : Handler r} {fuel : Nat} {q : Q} {v : Value}
    (h : rounds handler fuel q = some v) :
    ∃ k, k ≤ 4 * fuel ∧ run handler k q = some v := by
  induction fuel generalizing q with
  | zero => exact ⟨0, Nat.zero_le _, h⟩
  | succ n ih =>
    simp only [rounds] at h
    suffices ∃ j, j ≤ 4 * n + 1 ∧ run handler j (expose q) = some v by
      obtain ⟨j, limit, ok⟩ := this
      obtain ⟨k, _, bound, eq⟩ := expose_sound handler q j
      exact ⟨k, by omega, eq.trans ok⟩
    split at h
    · next w eq => exact ⟨0, Nat.zero_le _, eq.trans h⟩
    · next eq =>
      obtain ⟨t, step, tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k, bound, ok⟩ := ih tail
      refine ⟨k + 1, by omega, ?_⟩
      rw [run, eq]
      simp only [step, Option.bind_some, ok]

/-- A completed execution remains completed if given more steps. -/
private theorem run_more {handler : Handler r} {n k : Nat} {q : Q} {v : Value}
    (h : run handler n q = some v) (le : n ≤ k) : run handler k q = some v := by
  induction n generalizing q k with
  | zero =>
    change terminal q = some v at h
    cases k with
    | zero => exact h
    | succ k => rw [run, h]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [run] at h ⊢
      split at h
      · exact h
      · obtain ⟨s, step, tail⟩ := Option.bind_eq_some_iff.mp h
        exact Option.bind_eq_some_iff.mpr ⟨s, step, ih tail (by omega)⟩

/-- Every successful single-step replay also succeeds with the same number
of rounds, on the same state and handler, with exactly the same result. -/
theorem rounds_complete {handler : Handler r} {fuel : Nat} {q : Q} {v : Value}
    (h : run handler fuel q = some v) : rounds handler fuel q = some v := by
  induction fuel generalizing q with
  | zero => exact h
  | succ n ih =>
    obtain ⟨k, lower, _, eq⟩ := expose_sound handler q (n + 1)
    have rest := eq.symm.trans (run_more h lower)
    rw [run] at rest
    simp only [rounds]
    split at rest
    · exact rest
    · obtain ⟨s, step, tail⟩ := Option.bind_eq_some_iff.mp rest
      exact Option.bind_eq_some_iff.mpr ⟨s, step, ih tail⟩

/-- Check a call in rounds from the caller's chosen initial memory. -/
def checkRounds (start : Option Memory.State) (p : CheckedProgram) (handler : Handler r)
    (id : Clight.Ident) (args : List Value) (fuel : Nat) : Option (Clight.Function × Value) := do
  let f ← entry? p id
  let m ← start
  let v ← rounds (p := p) handler fuel (.calling (.internal f) args .stop m)
  return (f, v)

/--
The single-step fuel `4 * fuel` that covers `fuel` rounds: a round is at most three
continuation changes followed by one transition.
-/
def stepBound (fuel : Nat) := 4 * fuel

/-- Convert a round certificate into the original single-step execution equation.
The handler and its own runtime budget stay fixed throughout the conversion. -/
theorem checkFrom_of_rounds (start : Option Memory.State) (p : CheckedProgram) (handler : Handler r)
    (id : Clight.Ident) (args : List Value) (fuel : Nat) (out : Clight.Function × Value)
    (h : checkRounds start p handler id args fuel = some out) :
    checkFrom start p handler id args (stepBound fuel) = some out := by
  obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, le, runOk⟩ := rounds_sound hv
  exact Option.bind_eq_some_iff.mpr ⟨f, hf, Option.bind_eq_some_iff.mpr
    ⟨m, hm, Option.bind_eq_some_iff.mpr ⟨v, run_more runOk le, h⟩⟩⟩

/-- Lift replay from the supplied entry memory to every caller continuation.
The replay bound limits the check, not the executions covered by the theorem. -/
theorem totalFrom {B : Type} (start : Option Memory.State) (p : CheckedProgram) (handler : Handler r) (id : Clight.Ident)
    (f : Clight.Function) (args : List Value) (fuel : Nat) (out : B → Value)
    (inj : ∀ a b, out a = out b → a = b) (spec : B)
    (h : checkFrom start p handler id args fuel = some (f, out spec)) :
    TotalCorrect (clightSystem p r f) (inputsAt p r args start) (clightOutputs p r out inj)
      (fun _ => spec) := by
  obtain ⟨g, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have sound (x : ClightCall p r) (hx : (inputsAt p r args start).Rep () x) :
      (clightSystem p r f).Halts x ((clightSystem p r f).start x) ∧
        ∀ y, (clightSystem p r f).Run x y → y = out spec := by
    rcases x with ⟨vs, mem, k⟩
    change vs = args ∧ mem = _ ∧ k.IsCall at hx
    obtain ⟨rfl, rfl, hk⟩ := hx
    rw [hm]
    exact run_sound hv f _ hk
  exact ⟨fun _ x hx => (sound x hx).2, fun _ x hx => (sound x hx).1⟩

/-- Specialize the entry memory to the program’s initial global memory. -/
theorem total {B : Type} (p : CheckedProgram) (handler : Handler r) (id : Clight.Ident)
    (f : Clight.Function) (args : List Value) (fuel : Nat) (out : B → Value)
    (inj : ∀ a b, out a = out b → a = b) (spec : B)
    (h : check p handler id args fuel = some (f, out spec)) :
    TotalCorrect (clightSystem p r f) (inputs p r args) (clightOutputs p r out inj)
      (fun _ => spec) :=
  totalFrom (Global.initialMemory p.input) p handler id f args fuel out inj spec h

/-- **The value of a decision from a checked run.** Total correctness for a Boolean function `g` over the
calls of `f` in `p` and `r`, `g a = decide prop`, and a replay of the call on the arguments of `a`
that returns the value of `b` prove `decide prop = b`. The kernel evaluates the C code, not
`decide prop`. -/
theorem decide_eq_of_checkRounds {A : Type} {f : Clight.Function} {enc : A → List Value}
    {out : Bool → Value} {inj : ∀ b b', out b = out b' → b = b'} {g : A → Bool} {prop : Prop}
    [Decidable prop]
    (h : TotalCorrect (clightSystem p r f) (clightCallInputs p r enc) (clightOutputs p r out inj) g)
    {a : A} (hr : g a = decide prop) {b : Bool} (start : Option Memory.State) (handler : Handler r)
    (id : Clight.Ident) (fuel : Nat)
    (run : checkRounds start p handler id (enc a) fuel = some (f, out b)) : decide prop = b :=
  h.decide_eq_at hr (c := ())
    (totalFrom start p handler id f (enc a) (stepBound fuel) out inj b
      (checkFrom_of_rounds start p handler id (enc a) fuel _ run))
    (x := ⟨enc a, start.getD Memory.empty, .stop⟩) ⟨rfl, trivial⟩ ⟨rfl, rfl, trivial⟩

/-- **A decision from a checked run.** `decide_eq_of_checkRounds` for the value of `true` proves
`prop`. -/
theorem of_checkRounds {A : Type} {f : Clight.Function} {enc : A → List Value}
    {out : Bool → Value} {inj : ∀ b b', out b = out b' → b = b'} {g : A → Bool} {prop : Prop}
    [Decidable prop]
    (h : TotalCorrect (clightSystem p r f) (clightCallInputs p r enc) (clightOutputs p r out inj) g)
    {a : A} (hr : g a = decide prop) (start : Option Memory.State) (handler : Handler r)
    (id : Clight.Ident) (fuel : Nat)
    (run : checkRounds start p handler id (enc a) fuel = some (f, out true)) : prop :=
  of_decide_eq_true (decide_eq_of_checkRounds h hr start handler id fuel run)

end CertiLean.EndToEnd.Replay
