/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.CompCert.V318.Semantics.Rebase

/-! # A returning Clight statement inside a switch

A selected switch arm has a continuation for the remaining cases. When
the arm returns a defined value from a standalone execution, this suffix
can be inserted under its active statements and calls. The first return
or jump escaping the arm drops the inserted suffix. Requiring a defined
result excludes a fall through the end of the function body.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.ClightSemantics
variable {model : Model} {entry : FunctionEntry model}
  {base k : Continuation model}

/-- The outer statement is executing, or there is a pending frame. -/
private def InStatement : State model → Prop
  | .executing .. => True
  | .calling _ _ k _ | .returning _ k _ => k ≠ .stop

private theorem outside (done : base.callContinuation = .stop)
    (top : k.callContinuation = .stop) :
    (k.rebase base).callContinuation = k.callContinuation := by
  induction k with
  | stop => exact done
  | sequence _ _ ih => exact ih top
  | loopBody _ _ _ ih => exact ih top
  | loopIncrement _ _ _ ih => exact ih top
  | switch _ ih => exact ih top
  | call => contradiction

/-- Steps at the outer return or jump resume unchanged. All other steps
keep the continuation at the bottom of the pending frames. -/
private theorem insertStep {s t : State model} {trace : model.Trace}
    (done : base.callContinuation = .stop) (present : InStatement s)
    (safe : ∀ m, t ≠ .returning model.undefined .stop m)
    (h : Step model entry s trace t) :
    Step model entry (s.rebase base) trace t ∨
      (Step model entry (s.rebase base) trace (t.rebase base) ∧ InStatement t) := by
  cases h with
  | assign a b c d => exact .inr ⟨.assign a b c d, trivial⟩
  | setTemp a => exact .inr ⟨.setTemp a, trivial⟩
  | call a b c d e => exact .inr ⟨.call a b c d e, by intro eq; contradiction⟩
  | builtin a b => exact .inr ⟨.builtin a b, trivial⟩
  | sequence => exact .inr ⟨.sequence, trivial⟩
  | skipSequence => exact .inr ⟨.skipSequence, trivial⟩
  | continueSequence => exact .inr ⟨.continueSequence, trivial⟩
  | breakSequence => exact .inr ⟨.breakSequence, trivial⟩
  | ifThenElse a b => exact .inr ⟨.ifThenElse a b, trivial⟩
  | loop => exact .inr ⟨.loop, trivial⟩
  | skipLoopBody => exact .inr ⟨.skipLoopBody, trivial⟩
  | continueLoopBody => exact .inr ⟨.continueLoopBody, trivial⟩
  | breakLoopBody => exact .inr ⟨.breakLoopBody, trivial⟩
  | skipLoopIncrement => exact .inr ⟨.skipLoopIncrement, trivial⟩
  | breakLoopIncrement => exact .inr ⟨.breakLoopIncrement, trivial⟩
  | returnNone h =>
    rename_i k _
    have active : k.callContinuation ≠ .stop := by
      intro eq
      exact safe _ (by rw [eq])
    right
    refine ⟨?_, active⟩
    simp only [State.rebase]
    rw [← Continuation.callContinuation_rebase (fun eq => (active eq).elim)]
    exact .returnNone h
  | returnSome a b c =>
    rename_i k
    by_cases top : k.callContinuation = .stop
    · left
      simp only [State.rebase]
      rw [← outside done top]
      exact .returnSome a b c
    · right
      refine ⟨?_, top⟩
      simp only [State.rebase]
      rw [← Continuation.callContinuation_rebase (fun eq => (top eq).elim)]
      exact .returnSome a b c
  | skipCall call free =>
    rename_i k _
    cases k with
    | stop => exact (safe _ rfl).elim
    | call => exact .inr ⟨.skipCall trivial free, by intro eq; contradiction⟩
    | _ => exact call.elim
  | switch a b => exact .inr ⟨.switch a b, trivial⟩
  | skipSwitch => exact .inr ⟨.skipSwitch, trivial⟩
  | breakSwitch => exact .inr ⟨.breakSwitch, trivial⟩
  | continueSwitch => exact .inr ⟨.continueSwitch, trivial⟩
  | label => exact .inr ⟨.label, trivial⟩
  | goto found =>
    rename_i k _ _ _
    by_cases top : k.callContinuation = .stop
    · left
      apply Step.goto
      rw [outside done top]
      exact found
    · right
      refine ⟨.goto ?_, trivial⟩
      rw [Continuation.callContinuation_rebase (fun eq => (top eq).elim),
        findLabel_rebase, found]
      rfl
  | internalFunction a => exact .inr ⟨.internalFunction a, trivial⟩
  | externalFunction a => exact .inr ⟨.externalFunction a, present⟩
  | returnState => exact .inr ⟨.returnState, trivial⟩

private theorem insertSteps {s : State model} {traces : List model.Trace}
    {v : model.Value} {m : model.Memory} (done : base.callContinuation = .stop)
    (defined : v ≠ model.undefined) (present : InStatement s)
    (steps : Steps model entry s traces (.returning v .stop m)) :
    Steps model entry (s.rebase base) traces (.returning v .stop m) := by
  generalize terminal : State.returning v .stop m = t at steps ⊢
  induction steps with
  | refl => subst_vars; exact (present rfl).elim
  | @cons source trace middle traces target first rest ih =>
    have safe : ∀ u, middle ≠ .returning model.undefined .stop u := by
      intro u eq
      subst middle
      cases rest with
      | refl => cases terminal; contradiction
      | cons step _ => cases step
    rcases insertStep done present safe first with next | ⟨next, active⟩
    · exact .cons next rest
    · exact .cons next (ih active terminal)

/-- Run the same returning arm under any suffix of control statements
with no outstanding caller. The trace and returned memory are unchanged. -/
theorem Steps.underSwitch {fn : Clight.Function} {body : Clight.Statement}
    {locals : LocalEnvironment model} {temps : TempEnvironment model} {start final : model.Memory}
    {traces : List model.Trace} {v : model.Value}
    (steps : Steps model entry (.executing fn body .stop locals temps start)
      traces (.returning v .stop final)) (defined : v ≠ model.undefined)
    (done : base.callContinuation = .stop) :
    Steps model entry (.executing fn body base locals temps start) traces
      (.returning v .stop final) :=
  insertSteps (s := .executing fn body .stop locals temps start) done defined trivial steps

end CertiLean.CompCert.V318.ClightSemantics
