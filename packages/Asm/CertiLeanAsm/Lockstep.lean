/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Simulation
import CertiLeanAsm.Step.Call
import CertiLeanAsm.Step.Frame

/-!
# H1 from the steps

For every checked program `p` and every translation `q` of it (`Translate.program p.input = .OK q`):
* `final`: a final state of ours with result `w`, matched by `s'` (`Step.Match`), makes `s'` a
  final state of CompCert4Lean's with result `Translate.int32 w`, at every runtime and global
  environment;
* `initial`: every initial state of ours is matched by an initial state of `q`, at every runtime;
* `lockstep`: `Step.Match` at `Clight.globalenv q` is a lockstep
  simulation (`ClightSimulation.Lockstep`) at the runtime interface `closed`, at every external-call
  model: the plain steps by `Step.step`, assignments and calls by `Step.assign` and `Step.call`,
  builtins and external functions are impossible at `closed` (`Step.external`), and the entry into
  a function and the returns from it by `Step.internalFunction`, `Step.returnNone`,
  `Step.returnSome` and `Step.skipCall`;
* `clightAgrees`: H1 (`ClightAgrees p`) for every checked program `p`, and `hypotheses`: the
  structure `Hypotheses p` of the headline.
-/

namespace CertiLean.Lockstep

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.ClightSemantics (State Continuation LocalEnvironment
  TempEnvironment EvalExpr FinalState InitialState)
open CompCert4Lean.Cfrontend
open CompCert4Lean.Common.Events (E0)
open CompCert4Lean.Common.ExternalCalls (ExternalCalls)

variable {p : CheckedProgram} {q : Clight.program}

/-- **Final states agree.** For every checked program, runtime and global environment `ge`: if our
state `s` matches `s'` and is final with result `w`, then `s'` is a final state of CompCert4Lean's
Clight with result `Translate.int32 w`. -/
theorem final {runtime : Runtime.Interface} {ge : Clight.genv} {s : State (clightModel p runtime)}
    {s' : Clight.state} {w : UInt32} (hm : Step.Match p ge s s')
    (hf : FinalState (clightModel p runtime) s w) : Clight.final_state s' (Translate.int32 w) := by
  cases hf with
  | main =>
    cases hm with
    | returning _ _ _ hk =>
      cases hk
      exact .intro _ _

/-- **Initial states agree.** For every checked program `p`, runtime and translation `q` of `p`:
every initial state of ours is matched (`Step.Match` at `Clight.globalenv q`) by an initial state
of `q`, the call of the translated `main` with no arguments. -/
theorem initial (runtime : Runtime.Interface) (e : Translate.program p.input = .OK q)
    {s : State (clightModel p runtime)} (hs : InitialState (clightModel p runtime) p.input s) :
    ∃ s', Clight.initial_state q s' ∧ Step.Match p (Clight.globalenv q) s s' := by
  obtain ⟨_, _, _, rfl, hi, a⟩ := Globals.initial_state p runtime e hs
  exact ⟨_, hi, .calling (Globals.composites p e) (Globals.symbols p e) a .stop⟩

/-- **Lockstep simulation**, for every checked program `p`, translation `q` of `p` and external-call
model `xi`: `Step.Match` at `Clight.globalenv q` is a lockstep simulation of ours at the runtime
interface `closed` by CompCert4Lean's `Clight.semantics1 xi q`. -/
theorem lockstep (e : Translate.program p.input = .OK q)
    (xi : ExternalCalls) :
    ClightSimulation.Lockstep p q xi (Step.Match p (Clight.globalenv q)) where
  initial _ hs := initial closed e hs
  step hm hs := by
    have hs' := hs
    cases hs with
    | assign hl hr hc ha => exact Step.assign xi hm hl hr hc ha
    | call hc hf hl hfd ht => exact Step.call e xi hm hc hf hl hfd ht
    | builtin _ hx => exact (Step.external hx).elim
    | externalFunction hx => exact (Step.external hx).elim
    | internalFunction hentry => exact Step.internalFunction xi hm hentry
    | returnNone hfree => exact Step.returnNone xi hm hfree
    | returnSome hv hc hfree => exact Step.returnSome xi hm hv hc hfree
    | skipCall hk hfree => exact Step.skipCall xi hm hk hfree
    | skipSequence | skipLoopBody | skipLoopIncrement | skipSwitch =>
      exact (Step.step xi hm id hs').2
    | _ => exact (Step.step xi hm trivial hs').2
  final hm hf := final hm hf

/-- **H1**, for every checked program `p`: `ClightAgrees p`. -/
theorem clightAgrees : ClightAgrees p :=
  ClightSimulation.clightAgrees fun _ e xi => ⟨_, lockstep e xi⟩

/-- **The hypotheses of the headline**, for every checked program `p`: `Hypotheses p`, whose one
field H1 is `clightAgrees`. -/
theorem hypotheses : Hypotheses p :=
  ⟨clightAgrees⟩

end CertiLean.Lockstep
