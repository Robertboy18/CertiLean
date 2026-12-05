/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CompCert4Lean.Common.Behaviors

/-!
# The only behaviour of a determinate semantics with an output-only run

For every `determinate` semantics `L` (`terminates_unique`): if `Terminates t r` is a behaviour of
the program and the trace `t` is an `output_trace` (only volatile stores and annotations; the empty
trace `E0` is one), then it is the only behaviour of the program. CompCert's `Asm.semantics` is
`determinate`, so this applies to every compiled program.
-/

namespace CertiLean.Determinate

open CompCert4Lean.Common.Events
open CompCert4Lean.Common.Smallstep
open CompCert4Lean.Common.Behaviors

variable {L : semantics}

/-- Both parts of an output trace are output traces. -/
theorem output_trace_app {t1 t2 : trace} (h : output_trace (Eapp t1 t2)) :
    output_trace t1 ∧ output_trace t2 := by
  induction t1 with
  | nil => exact ⟨trivial, h⟩
  | cons ev t1 ih => exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩

/-- Traces that match an output trace are equal to it. -/
theorem match_traces_output {ge} {t1 t2 : trace} (m : match_traces ge t1 t2)
    (o : output_trace t1) : t1 = t2 := by
  cases m <;> first | rfl | simp_all [output_trace, output_event]

/-- In a determinate semantics, a step with an output trace is the only step of its state. -/
theorem step_output_unique (det : determinate L) {s s1 s2 : state L} {t1 t2 : trace}
    (h1 : step L (globalenv L) s t1 s1) (o : output_trace t1)
    (h2 : step L (globalenv L) s t2 s2) : t2 = t1 ∧ s2 = s1 := by
  obtain ⟨m, e⟩ := det.sd_determ s t1 s1 t2 s2 h1 h2
  obtain rfl := match_traces_output m o
  exact ⟨rfl, (e rfl).symm⟩

/-- A final state of a determinate semantics takes no step. -/
theorem final_no_star (det : determinate L) {s s' : state L} {r t}
    (f : final_state L s r) (h : star (step L) (globalenv L) s t s') : t = E0 ∧ s' = s := by
  match h with
  | .star_refl _ => exact ⟨rfl, rfl⟩
  | .star_step _ _ _ _ _ _ hstep _ _ => exact (det.sd_final_nostep s r f _ _ hstep).elim

private theorem silent_inv {s : state L} (h : forever_silent (step L) (globalenv L) s) :
    ∃ s2, step L (globalenv L) s E0 s2 ∧ forever_silent (step L) (globalenv L) s2 :=
  forever_silent_casesOn
    (motive := fun s => ∃ s2, step L (globalenv L) s E0 s2 ∧ forever_silent (step L) (globalenv L) s2)
    (fun _ {s2} hstep htail => ⟨s2, hstep, htail⟩) h

private theorem reactive_inv {s : state L} {T} (h : forever_reactive (step L) (globalenv L) s T) :
    ∃ s2 t T', star (step L) (globalenv L) s t s2 ∧ t ≠ E0 ∧
      forever_reactive (step L) (globalenv L) s2 T' ∧ T = Eappinf t T' :=
  forever_reactive_casesOn
    (motive := fun s T => ∃ s2 t T', star (step L) (globalenv L) s t s2 ∧ t ≠ E0 ∧
      forever_reactive (step L) (globalenv L) s2 T' ∧ T = Eappinf t T')
    (fun _ s2 t T hstar hne htail => ⟨s2, t, T, hstar, hne, htail, rfl⟩) h

/-- In a determinate semantics, every behaviour of a state that reaches a final state with result
`r` by an output trace `t` is `Terminates t r`. -/
theorem state_terminates_unique (det : determinate L) {s s' : state L} {t r}
    (h : star (step L) (globalenv L) s t s') :
    output_trace t → final_state L s' r → ∀ b, state_behaves L s b → b = Terminates t r := by
  induction h with
  | star_refl s =>
    intro _ f b hb
    cases hb with
    | state_terminates t' s' r' hstar hfinal =>
      obtain ⟨rfl, rfl⟩ := final_no_star det f hstar
      rw [det.sd_final_determ _ _ _ hfinal f]
    | state_diverges t' s' hstar hforever =>
      obtain ⟨rfl, rfl⟩ := final_no_star det f hstar
      obtain ⟨_, hstep, _⟩ := silent_inv hforever
      exact (det.sd_final_nostep _ _ f _ _ hstep).elim
    | state_reacts T hforever =>
      obtain ⟨_, _, _, hstar, hne, _, _⟩ := reactive_inv hforever
      exact (hne (final_no_star det f hstar).1).elim
    | state_goes_wrong t' s' hstar _ hnofinal =>
      obtain ⟨rfl, rfl⟩ := final_no_star det f hstar
      exact (hnofinal r f).elim
  | star_step s1 t1 s2 t2 s3 t hstep _ htrace ih =>
    intro o f b hb
    subst htrace
    obtain ⟨o1, o2⟩ := output_trace_app o
    cases hb with
    | state_terminates t' s' r' hstar hfinal =>
      match hstar with
      | .star_refl _ => exact (det.sd_final_nostep _ _ hfinal _ _ hstep).elim
      | .star_step _ _ _ tb _ _ hstep' hstar' htr =>
        obtain ⟨rfl, rfl⟩ := step_output_unique det hstep o1 hstep'
        cases ih o2 f _ (state_terminates _ _ hstar' hfinal)
        rw [htr]
    | state_diverges t' s' hstar hforever =>
      match hstar with
      | .star_refl _ =>
        obtain ⟨_, hstep', hforever'⟩ := silent_inv hforever
        obtain ⟨-, rfl⟩ := step_output_unique det hstep o1 hstep'
        cases ih o2 f _ (state_diverges _ (star_refl _ _ _) hforever')
      | .star_step _ _ _ _ _ _ hstep' hstar' _ =>
        obtain ⟨-, rfl⟩ := step_output_unique det hstep o1 hstep'
        cases ih o2 f _ (state_diverges _ hstar' hforever)
    | state_reacts T hforever =>
      obtain ⟨_, _, _, hstar, hne, hforever', _⟩ := reactive_inv hforever
      match hstar with
      | .star_refl _ => exact (hne rfl).elim
      | .star_step _ _ _ _ _ _ hstep' hstar' _ =>
        obtain ⟨-, rfl⟩ := step_output_unique det hstep o1 hstep'
        cases ih o2 f _ (state_reacts _
          (star_forever_reactive _ _ _ _ _ _ _ _ hstar' hforever'))
    | state_goes_wrong t' s' hstar hnostep hnofinal =>
      match hstar with
      | .star_refl _ => exact (hnostep _ _ hstep).elim
      | .star_step _ _ _ _ _ _ hstep' hstar' _ =>
        obtain ⟨-, rfl⟩ := step_output_unique det hstep o1 hstep'
        cases ih o2 f _ (state_goes_wrong _ hstar' hnostep hnofinal)

/-- In a determinate semantics, a terminating behaviour `Terminates t r` of a program whose trace
`t` is an output trace is its only behaviour. -/
theorem terminates_unique (det : determinate L) {t r}
    (hp : program_behaves L (Terminates t r)) (o : output_trace t) :
    ∀ b, program_behaves L b → b = Terminates t r := by
  intro b hb
  cases hp with
  | program_runs s _ hinit hbeh =>
    cases hbeh with
    | state_terminates _ s' _ hstar hfinal =>
      cases hb with
      | program_runs s0 _ hinit0 hbeh0 =>
        rw [det.sd_initial_determ _ _ hinit0 hinit] at hbeh0
        exact state_terminates_unique det hstar o hfinal b hbeh0
      | program_goes_initially_wrong hnoinit => exact (hnoinit s hinit).elim

end CertiLean.Determinate
