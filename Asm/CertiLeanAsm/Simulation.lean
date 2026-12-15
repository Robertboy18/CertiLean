/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Expr
import CertiLeanAsm.Hypotheses

/-!
# H1 from a lockstep simulation

For every checked program `p` and every translation `q` of it, H1 (`ClightAgrees p`) follows from a
lockstep simulation (`Lockstep`) of our Clight semantics of `p` at the runtime interface `closed` by
CompCert4Lean's `Clight.semantics1 xi q`, at every external-call model `xi`: a relation `R` between
the states such that
* every initial state of ours is related to an initial state of CompCert4Lean's;
* every step of ours from a state related to `s'` is matched by one step of `Clight.step1` from `s'`
  with the empty trace, to a related state;
* a final state of ours with result `w` is related only to final states with result
  `Translate.int32 w`.

`star` carries a run of ours to a run of CompCert4Lean's, and `clightAgrees` gives H1. The relation is
a parameter here.
-/

namespace CertiLean.ClightSimulation

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Smallstep
open CompCert4Lean.Common.Behaviors
open CompCert4Lean.Cfrontend

/-- A lockstep simulation of our Clight semantics of `p` at `closed` by CompCert4Lean's
`Clight.semantics1 xi q`, through the relation `R`. -/
structure Lockstep (p : CheckedProgram) (q : Clight.program) (xi : ExternalCalls)
    (R : ClightSemantics.State (clightModel p closed) → Clight.state → Prop) : Prop where
  initial : ∀ s, ClightSemantics.InitialState (clightModel p closed) p.input s →
    ∃ s', Clight.initial_state q s' ∧ R s s'
  step : ∀ {s t s2 s'}, R s s' →
    ClightSemantics.Step (clightModel p closed) (Laws.Clight1FunctionEntry p closed) s t s2 →
    ∃ s2', Clight.step1 xi (Clight.globalenv q) s' E0 s2' ∧ R s2 s2'
  final : ∀ {s w s'}, R s s' → ClightSemantics.FinalState (clightModel p closed) s w →
    Clight.final_state s' (Translate.int32 w)

variable {p : CheckedProgram} {q : Clight.program} {xi : ExternalCalls}
  {R : ClightSemantics.State (clightModel p closed) → Clight.state → Prop}

/-- Given `Lockstep`, every run of ours from a state related to `s'` is matched by a run of
`Clight.step1` from `s'` with the empty trace, to a related state. -/
theorem star (h : Lockstep p q xi R) :
    ∀ {s ts f s'},
      ClightSemantics.Steps (clightModel p closed) (Laws.Clight1FunctionEntry p closed) s ts f →
        R s s' → ∃ f', CompCert4Lean.Common.Smallstep.star (Clight.step1 xi) (Clight.globalenv q) s' E0 f' ∧ R f f'
  | _, _, _, _, .refl _, hr => ⟨_, .star_refl _, hr⟩
  | _, _, _, _, .cons hs ht, hr =>
    let ⟨_, hm, hr'⟩ := h.step hr hs
    let ⟨f', hf, hr''⟩ := star h ht hr'
    ⟨f', .star_step _ _ _ _ _ _ hm hf rfl, hr''⟩

/-- **H1 from a lockstep simulation.** For every checked program `p`: if every translation `q` of
`p` has a lockstep simulation at every external-call model, then `ClightAgrees p`. -/
theorem clightAgrees
    (h : ∀ q, Translate.program p.input = .OK q → ∀ xi, ∃ R, Lockstep p q xi R) :
    ClightAgrees p := by
  intro q hq w ⟨s, hs⟩ hrun xi
  obtain ⟨R, hl⟩ := h q hq xi
  obtain ⟨s', hs', hr⟩ := hl.initial s hs
  obtain ⟨ts, f, hsteps, hfinal⟩ := hrun s hs
  obtain ⟨f', hstar, hr'⟩ := star hl hsteps hr
  exact .program_runs _ _ hs' (.state_terminates _ _ _ hstar (hl.final hr' hfinal))

/-- A program with no initial state of ours has a lockstep simulation, through the empty relation. -/
theorem Lockstep.of_noInitial
    (h : ∀ s, ¬ ClightSemantics.InitialState (clightModel p closed) p.input s) :
    Lockstep p q xi fun _ _ => False where
  initial s hs := (h s hs).elim
  step hr := hr.elim
  final hr := hr.elim

/-! ## Checks -/

/-- The program with no definitions, composite types or public names has no initial state, so the
empty relation is a lockstep simulation of it (`Lockstep.of_noInitial`). This is a check of that
case only; `headline` uses the simulation of every checked program, `Lockstep.lockstep`. -/
example (q : Clight.program) (xi : ExternalCalls) :
    Lockstep Expr.blank q xi fun _ _ => False :=
  Lockstep.of_noInitial fun _ hs => by
    rcases hs with ⟨_, hsymbol, _, _⟩
    cases hsymbol

end CertiLean.ClightSimulation
